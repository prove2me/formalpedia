-- Prove2me | Theorems.hex_9d.hex_b2.Thm_GlobalTheory_SplitReps_exists_repsR_at
-- name    : GlobalTheory.SplitReps.exists_repsR_at
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T16:16:02.659264+00:00
-- url     : https://prove2.me/theorems/9db200d5-8781-517e-8571-1f1c063830c5
-- title:
--   Split Reps: exists reps R at
-- statement:
--   The Split Reps construction uses the exists reps R at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsRepsOfFiniteIndex.lean#L258-L269
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsRepsOfFiniteIndex.lean#L258-L269

import Mathlib
import Definitions.hex_66.hex_46.Def_Formalism_LocalToGlobal_IndefiniteReal_ThPinsR
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_65.hex_22.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClassPinsRec
import Definitions.hex_41.hex_75.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MovedOfSplitPl
import Definitions.hex_25.hex_37.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsRepSuppSplit
import Definitions.hex_09.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsSplitIdempotentsOfRelTraceOneModTwo
import Definitions.hex_0b.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsPrincipalLevelSubgroupOpen
import Definitions.hex_44.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsSplitAt
import Definitions.hex_9d.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvalVAlgebraMapMem
import Definitions.hex_37.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinCongMemLevEnv
import Definitions.hex_6e.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsRepsOfFiniteIndex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SplitReps
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.IndefR.FWT Formalism.L2.DIV
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (i : Fin D.R.m)

theorem GlobalTheory.SplitReps.exists_repsR_at (K' : Type) [Field K'] (t : T0) {J' : Subgroup (Bridge.Gf (Vc D i))} (hle : J' ≤ levJ R i t)
    (hidx : J'.relIndex (levJ R i t) ≠ 0) {N₀ : ℕ} (hN₀ : 0 < N₀)
    (hK : ∀ k ∈ GfC (Vc D i), GlobalTheory.Member.FinCong (Vc D i) N₀ k → fin _ k ∈ J') {bad : ℕ} (hb : 0 < bad)
    (hbad : ∀ PP, PP ∈ R.Pg ∨ PP ∈ R.Q t → ((bad : ℕ) : 𝓞 D.host.E) ∈ PP.asIdeal) {M : ℕ} (hM : 0 < M) :
    ∃ (m : ℕ) (h : Fin m → GA D (Vc D i)) (gam : Fin m → ℕ) (vol : K'),
      RepsR R i t h bad J' (fun k => Bridge.hLat (Vc D i) (fin _ (h k))) gam vol ∧ (∀ k, 0 < gam k) ∧
      ∀ k, GlobalTheory.UnRep.SuppSplit (GlobalTheory.Member.cF D) (bad * M) (finHom (Vc D i) (h k)).1 := by sorry
