-- Prove2me | Theorems.hex_6b.hex_6d.Thm_GlobalTheory_CompanionTheory_MM_LatStd_mulVec_mem_intLoc
-- name    : GlobalTheory.CompanionTheory.MM.LatStd.mulVec_mem_intLoc
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-08T07:00:11.279484+00:00
-- url     : https://prove2.me/theorems/6b6d0c94-cdde-5c49-8c62-6e9ea6bba05d
-- title:
--   Lat Std: mul Vec mem int Loc
-- statement:
--   The Lat Std construction uses the mul Vec mem int Loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EventuallyMapLatLocEqLatO.lean#L49-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EventuallyMapLatLocEqLatO.lean#L49-L53

import Mathlib
import Definitions.hex_54.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdjOne
import Definitions.hex_80.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EventuallyLocalLatticeCompletionEqCoordinateLatt
import Definitions.hex_f9.hex_db.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EventuallyMapLatLocEqLatO
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC GlobalTheory.CompanionTheory.IwaAd PositivityTheory.PfSWUS GlobalTheory.CompanionTheory.SiegelND GlobalTheory.CompanionTheory.MM
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MM GlobalTheory.CompanionTheory.MM.LatStd
open NumberField IsDedekindDomain Filter
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
omit [NumberField E]

theorem GlobalTheory.CompanionTheory.MM.LatStd.mulVec_mem_intLoc {n : ℕ} {v : HeightOneSpectrum (𝓞 F)} {M : Matrix (Fin n) (Fin n) (HeckeCharacterZeroLocus.SiegelWeilU.Fv F v ⊗[F] E)}
    (hM : ∀ a c, M a c ∈ intLoc F E v) {x : Fin n → HeckeCharacterZeroLocus.SiegelWeilU.Fv F v ⊗[F] E} (hx : ∀ c, x c ∈ intLoc F E v)
    (a : Fin n) : M.mulVec x a ∈ intLoc F E v := by sorry
