-- Prove2me | Theorems.hex_b2.hex_ac.Thm_GlobalTheory_Mem_Col2_TypeLev_exists_gLevH
-- name    : GlobalTheory.Mem.Col2.TypeLev.exists_gLevH
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T07:24:46.077881+00:00
-- url     : https://prove2.me/theorems/b2acc6d3-a25d-5bba-8067-6e4466a3c76c
-- title:
--   Type Lev: exists g Lev H
-- statement:
--   The Type Lev construction uses the exists g Lev H property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsPtOfOfDecoRaw.lean#L255-L336
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsPtOfOfDecoRaw.lean#L255-L336

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_37.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemPrinCongOfSm
import Definitions.hex_18.hex_73.Def_Formalism_LocalToGlobal_Columns_RecLevelLoc
import Definitions.hex_90.hex_de.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_SplitStab
import Definitions.hex_43.hex_8d.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SplitIntLoc
import Definitions.hex_4b.hex_67.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemIdSOfResSEqZero
import Definitions.hex_ce.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPtOfOfDecoRaw
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.UG Formalism.UG.P Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Col2 Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TypeLev
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
variable [StarRing E] {hc : CMData F E} [NeZero n] {ST SG Q : Finset (HeightOneSpectrum (𝓞 E))}

theorem GlobalTheory.Mem.Col2.TypeLev.exists_gLevH {K : Type} [Field K] {T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 F))} {gp : Fin 2 → ℕ}
    {J : Matrix (Fin n) (Fin n) E} (hJ : J = 1) (S : StepLevel F E hc.sig J T f bad) {G : GLoc F E hc.sig gp} (C : Cmp G SG)
    (hbad : ∀ v, v ∈ bad ↔ ∃ j, (gp j : 𝓞 F) ∈ v.asIdeal)
    (hL : ∀ v ∈ bad, Formalism.L2.Herm.locL v S.Lb = Formalism.L2.Herm.locL v (Formalism.L2.Col.stdLat E n))
    {Λ : LevFam E K n SG} {emb : K →+* ℂ} (hR : RdLev hc S.U S.chi bad Λ emb)
    (H : ∀ (j : Fin 2) (v : HeightOneSpectrum (𝓞 F)), (gp j : 𝓞 F) ∈ v.asIdeal → Subgroup (GL (Fin n) (kv F v)))
    (lam : ∀ j v h, H j v h →* ℂˣ)
    (d : ∀ (j : Fin 2) (v : HeightOneSpectrum (𝓞 F)), (gp j : 𝓞 F) ∈ v.asIdeal → GL (Fin n) (v.adicCompletionIntegers F))
    (hH : ∀ j v h M, M ∈ (Λ (C.W j v h)).H ↔ bc (C.e j v h).toRingHom M ∈ H j v h)
    (hlam : ∀ j v h M hM hM', ((lam j v h ⟨bc (C.e j v h).toRingHom M, hM'⟩ : ℂˣ) : ℂ) =
      emb (((Λ (C.W j v h)).lam ⟨M, hM⟩ : Kˣ) : K))
    (hd : ∀ j v h, ∀ M ∈ H j v h, Commute (bc (IsLocalRing.residue _) (d j v h)) M) :
    ∃ V : GLevH S G H lam, ∀ j v h, V.fr j v h = bc (algebraMap (v.adicCompletionIntegers F) (v.adicCompletion F)) (d j v h) := by sorry
