-- Prove2me | Theorems.hex_66.hex_b1.Thm_GlobalTheory_Mean4O_ReadsProj_reads_proj_of
-- name    : GlobalTheory.Mean4O.ReadsProj.reads_proj_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T17:54:27.972487+00:00
-- url     : https://prove2.me/theorems/66b12795-02cc-51e2-9f77-54952fd14b93
-- title:
--   Reads Proj: reads proj of
-- statement:
--   The Reads Proj construction uses the reads proj of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HalfWeightLocPot.lean#L156-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HalfWeightLocPot.lean#L156-L181

import Mathlib
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_58.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ChernOn
import Definitions.hex_24.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictChernPart
import Definitions.hex_32.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstChernClassPotential
import Definitions.hex_c7.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MIntEqOfLeviEq
import Definitions.hex_a9.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartDirectionalDerivativeRegularCoordinate
import Definitions.hex_1a.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HalfWeightLocPot
import Theorems.hex_6d.hex_f1.Thm_GlobalTheory_DvrModel_isIntegral
import Theorems.hex_3d.hex_ae.Thm_GlobalTheory_IsAffineQuotient_isIntegral
import Theorems.hex_80.hex_53.Thm_GlobalTheory_Retract_isIntegral
import Theorems.hex_44.hex_8f.Thm_GlobalTheory_Serre_IsLinearHom_int
import Theorems.hex_54.hex_87.Thm_P2M_Formalism_L2_PjFree_regular__int_f20b464cd2c4
import Theorems.hex_4f.hex_b3.Thm_P2M_Formalism_L2_Pj_regular__int_b2f6c2b2cf1a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory GlobalTheory.ArInt GlobalTheory.Mean4O GlobalTheory.CxPts
open GlobalTheory GlobalTheory.Mean4O GlobalTheory.Mean4O.ReadsProj
open ProjSpace
variable (N : ℕ)

theorem GlobalTheory.Mean4O.ReadsProj.reads_proj_of (N : ℕ) (H : (calc₀ N).ChernOn (fun _ => 0) (pts N) 1 (fun _ : Unit => hermitianTwistingSheaf ℤ N) (cls₀ N) →
      ∃ (K : Calc (man N)) (v : Unit → K.V),
        (∀ i σ, LeviEq ((man N).A σ) (K.c1 (v i) σ) ((calc₀ N).c1 (cls₀ N i) σ)) ∧
        K.ChernOn (fun _ => 0) (pts N) 1 (fun _ : Unit => hermitianTwistingSheaf ℤ N) v ∧
        @Calc.NumOn N (man N) ℤ _ _ (PSpace.str ℤ N) K (fun _ => 0) (pts N) 1 Unit _ (fun _ => hermitianTwistingSheaf ℤ N) v
          (isArithVar_int N).isIntegral) :
    ∃ (M : Man N) (K : Calc M) (ε : (ℤ →+* ℂ) → Fin (M.n + 1))
    (π : ∀ σ, CxPts (PSpace.str ℤ N) σ → M.X (ε σ)) (v : Unit → K.V), (∀ σ, Function.Injective (π σ)) ∧
    0 < M.int (fun _ => K.c1 (v ())) (fun _ _ => 1) ∧
    @Calc.Reads N M ℤ _ _ (PSpace.str ℤ N) K ε π 1 Unit _ (fun _ => GlobalTheory.ProjSpace.hermitianTwistingSheaf ℤ N) v
      (GlobalTheory.ProjSpace.isArithVar_int N).isIntegral := by sorry
