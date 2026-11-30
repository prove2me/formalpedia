-- Prove2me | Theorems.hex_a0.hex_a0.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_localIdx
-- name    : Formalism.MainNotions.Gaps.EtaleWeightGaps.localIdx
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:58:32.601998+00:00
-- url     : https://prove2.me/theorems/a0a07aee-7569-5042-b381-a4932931722d
-- title:
--   Etale Weight Gaps: local Idx
-- statement:
--   The Etale Weight Gaps construction uses the local Idx property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/JWMggWMem.lean#L70-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/JWMggWMem.lean#L70-L145

import Definitions.hex_a1.hex_e8.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_GeneratorsLeRestrictedSpan
import Definitions.hex_c3.hex_a2.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ExistsIrreducibleLocToCompl
import Definitions.hex_4c.hex_09.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_IteratedWeightAtVanishingOrder
import Definitions.hex_09.hex_1c.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ExistsCoeffOfMemSpan
import Definitions.hex_3a.hex_63.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_IsLatticeOfAdmissible
import Definitions.hex_a8.hex_ac.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_VEtNonnegOfTied
import Definitions.hex_d5.hex_da.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_JWMggWMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
variable {X : PJ D B P j} {wL wF : WeightFamilies.Wt D j} {T : ℕ} (G : GlobalFamilyData X (addL wF wL T) wL wF)
  (la : HeightOneSpectrum (𝓞 B.KO))

theorem Formalism.MainNotions.Gaps.EtaleWeightGaps.localIdx (Q : LocalPointData G la) (S : Scal B) (CRm c : ℝ) (e : ℕ) (νs cp : ℝ) (v : PtsG G la → ℝ) [Fintype (PtsG G la)]
    (hM : Submodule.IsLattice B.KO (B.Mlat j (addL wF wL T)))
    (hΘM : X.Theta S (addL wF wL T) wL wF T ≤ X.Msup (addL wF wL T))
    (hspK : Submodule.span B.KO (X.Thc S.sK (addL wF wL T) : Set (B.Cusp j (addL wF wL T))) = ⊤)
    (hT1 : 1 ≤ T) (hDT : WeightFamilies.dimY D j ≤ T)
    (hw : ∀ k, G.w k ∈ X.WWc S.sW wL) (hwM : ∀ k, G.w k ∈ B.Mlat j wL)
    (hth' : ∀ i, G.th' i ∈ X.Thc S.sF wF) (hth'M : ∀ i, G.th' i ∈ B.Mlat j wF)
    (hth0 : ∀ k, G.th0 k ∈ X.Thc S.s0 (X.wF0 wL wF)) (hth0M : ∀ k, G.th0 k ∈ B.Mlat j (X.wF0 wL wF))
    (hal : ∀ k, ∑ i, G.alz k i = a0 D j T)
    (hzc : ∀ k β, X.inc _ (G.zc k β) = (Formalism.MainNotions.Gaps.SizeBoundsAlt.zPoly X G.w (G.alz k) (G.th0 k)).coeff β)
    (hdet : ∃ φ : Fin G.rz → B.Cusp j (addL wF wL T) →ₗ[B.KO] B.KO, Formalism.MainNotions.Gaps.SizeBoundsAlt.detPoly φ G.zc ≠ 0)
    (hthK : ∀ i, ((G.th i : B.Mlat j (addL wF wL T)) : B.Cusp j (addL wF wL T)) ∈ X.Thc S.sK (addL wF wL T))
    (hsp : Submodule.span B.KO (Set.range fun i => ((G.th i : B.Mlat j (addL wF wL T)) : B.Cusp j (addL wF wL T))) ⊔
      WeightFamilies.MggK B CRm T c j (addL wF wL T) = ⊤)
    (hB : InBasis G la) (hC : Q.InCurve) (hTie : Q.InTie S)
    (hCM : Submodule.span (Kp X la G.N) ((fun F => emb X la G.N (X.inc (addL wF wL T) F)) ''
        (WeightFamilies.MggK B CRm T c j (addL wF wL T) : Set (B.Cusp j (addL wF wL T)))) ≤
      Submodule.span (Kp X la G.N)
        ({v | ∃ (al : Fin (WeightFamilies.dimY D j) → ℕ) (i : Fin G.del), ∑ i, al i < a0 D j T ∧
            v = secPow X la G.w al * sec X la G.w 0 ^ (T - ∑ i, al i) * emb X la G.N (X.inc wF (G.th' i))} ∪
         Set.range (zK G la)))
    (hcp : 0 ≤ cp) (hv : ∀ ζ, 0 ≤ v ζ) (hν : ∀ ζ, Q.nu S ζ ≤ νs + cp * v ζ) (he : (T : ℝ) * νs ≤ (e : ℝ))
    (hLB : Module.length (Op X la G.N) (↥(Q.AA T) ⧸ (firstLength_le_prime_bound G la T).comap (Q.AA T).subtype) ≤
      ((Nat.choose (T - 1) (WeightFamilies.dimY D j) * Q.Ila.toNat : ℕ) : ℕ∞))
    (hLP : Module.length (Op X la G.N) (↥(Q.AAp T (Q.mm S T e)) ⧸ (Q.AA T).comap (Q.AAp T (Q.mm S T e)).subtype) ≤
      ((Nat.choose (T - 1) (WeightFamilies.dimY D j) * ∑ᶠ ζ, Q.mm S T e ζ * fdeg ζ : ℕ) : ℕ∞))
    (U : Submodule (X.Kl la) ↥(T0.WL X (addL wF wL T) la)) :
    (Formalism.LatticeIndexTer.idx (X.Ol la) ↥(T0.WL X (addL wF wL T) la) (T0.MW X (addL wF wL T) la ⊓ U.restrictScalars (X.Ol la))
              (T0.ThW X S (addL wF wL T) wL wF T la ⊓ U.restrictScalars (X.Ol la)) : ℝ) ≤
      (e : ℝ) * (finrank (X.Kl la) U : ℝ) +
        (Nat.choose (T - 1) (WeightFamilies.dimY D j) : ℝ) *
          ((T : ℝ) * cp * ∑ ζ, ((ep (unifO X la G.N) ζ : ℝ) * (fdeg ζ : ℝ)) * v ζ) +
        (Nat.choose (T - 1) (WeightFamilies.dimY D j) : ℝ) * (Q.Ila.toNat : ℝ) +
        (Formalism.MainNotions.Gaps.SizeBoundsAlt.gaussC (B.Mlat j (addL wF wL T)) G.zc la : ℝ) +
        ((WeightFamilies.lenAt B la (WeightFamilies.Qm B CRm T c j (addL wF wL T) ⧸ Submodule.span (𝓞 B.KO)
          (Set.range fun i : Fin G.rq => (Submodule.Quotient.mk (G.th i) : WeightFamilies.Qm B CRm T c j (addL wF wL T))))).toNat : ℝ) := by sorry
