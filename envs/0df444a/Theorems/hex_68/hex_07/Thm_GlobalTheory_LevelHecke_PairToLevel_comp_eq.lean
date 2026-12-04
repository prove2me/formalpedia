-- Prove2me | Theorems.hex_68.hex_07.Thm_GlobalTheory_LevelHecke_PairToLevel_comp_eq
-- name    : GlobalTheory.LevelHecke.PairToLevel.comp_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T04:06:27.182291+00:00
-- url     : https://prove2.me/theorems/68070000-8e26-5292-a08a-e0215e0a93f0
-- title:
--   Pair To Level: comp eq
-- statement:
--   The Pair To Level construction uses the comp eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RationalUnitaryPairToPairComponentMemLocalLevel.lean#L140-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RationalUnitaryPairToPairComponentMemLocalLevel.lean#L140-L144

import Mathlib
import Definitions.hex_36.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GlESymmApply
import Definitions.hex_2e.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryCompletionMapsDualLattices
import Definitions.hex_86.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DualLatticeBidual
import Definitions.hex_7c.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClassLatticeSupPrimeDualLocalizationEq
import Definitions.hex_de.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RationalUnitaryPairToPairComponentMemLocalLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.L2.Forms Formalism.UG Formalism.L2.GlobalTheoryTheory.LocalLatticeBases NumberField IsDedekindDomain Matrix GlobalTheory.LevelHecke
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.LevelHecke GlobalTheory.LevelHecke.PairToLevel
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
set_option synthInstance.maxHeartbeats 400000

theorem GlobalTheory.LevelHecke.PairToLevel.comp_eq {n : ℕ} (v : HeightOneSpectrum (𝓞 F)) (y y' : GL (Fin n) (E ⊗[F] FiniteAdeleRing (𝓞 F) F)) (γ : GL (Fin n) E) :
    bc (prV (E := E) v) (y⁻¹ * bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) γ * y') =
      (bc (prV (E := E) v) y)⁻¹ * bc (inclE (F := F) (v.adicCompletion F)) γ * bc (prV (E := E) v) y' := by sorry
