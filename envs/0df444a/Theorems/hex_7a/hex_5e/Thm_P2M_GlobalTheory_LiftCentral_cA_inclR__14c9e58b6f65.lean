-- Prove2me | Theorems.hex_7a.hex_5e.Thm_P2M_GlobalTheory_LiftCentral_cA_inclR__14c9e58b6f65
-- name    : P2M_GlobalTheory_LiftCentral_cA_inclR__14c9e58b6f65
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:50:45.952094+00:00
-- url     : https://prove2.me/theorems/7a5e57da-4b40-5b1b-97f3-2e1b050dcf50
-- title:
--   P2 M Global Theory Lift Central c A incl R  14c9e58b6f65: P2 M Global Theory Lift Central c A incl R  14c9e58b6f65
-- statement:
--   The P2 M Global Theory Lift Central c A incl R  14c9e58b6f65 construction uses the P2 M Global Theory Lift Central c A incl R  14c9e58b6f65 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalHeisenbergCenterExists.lean#L164-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalHeisenbergCenterExists.lean#L164-L165

import Mathlib
import Definitions.hex_cf.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisZero
import Definitions.hex_f1.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalHeisenbergCenterExists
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.QhtUnip
noncomputable section
open GlobalTheory GlobalTheory.LiftCentral
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem P2M_GlobalTheory_LiftCentral_cA_inclR__14c9e58b6f65 (σ : E →ₐ[F] E) (e : E) : cA σ (inclR (F := F) (AF F) e) = inclR (F := F) (AF F) (σ e) := by sorry

alias «GlobalTheory».«LiftCentral».«cA_inclR'» := P2M_GlobalTheory_LiftCentral_cA_inclR__14c9e58b6f65
