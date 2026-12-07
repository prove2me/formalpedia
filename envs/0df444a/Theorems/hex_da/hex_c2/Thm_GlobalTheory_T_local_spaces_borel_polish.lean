-- Prove2me | Theorems.hex_da.hex_c2.Thm_GlobalTheory_T_local_spaces_borel_polish
-- name    : GlobalTheory.T.local_spaces_borel_polish
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T20:03:07.132484+00:00
-- url     : https://prove2.me/theorems/dac26b88-3e71-5bda-95e1-502439f49fb6
-- title:
--   T: local spaces borel polish
-- statement:
--   The T construction uses the local spaces borel polish property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalSpacesBorelPolishStatement.lean#L11-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalSpacesBorelPolishStatement.lean#L11-L16

import Mathlib
import Definitions.hex_ce.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalSpacesBorelPolish
import Mathlib
import Definitions.hex_5e.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabAtPair
import Definitions.hex_b2.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalSpacesBorelPolishStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)
open GlobalTheory.ThK.LemF.QuotInv
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.local_spaces_borel_polish : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (m : ℕ) (v : Pl F),
    (LocallyCompactSpace (vecAt F E m (evFin F v)) ∧ SecondCountableTopology (vecAt F E m (evFin F v)) ∧
      T2Space (vecAt F E m (evFin F v)) ∧ BorelSpace (vecAt F E m (evFin F v))) ∧
    (LocallyCompactSpace (skewAt σ (evFin F v)) ∧ SecondCountableTopology (skewAt σ (evFin F v)) ∧
      T2Space (skewAt σ (evFin F v)) ∧ BorelSpace (skewAt σ (evFin F v))) := by sorry
