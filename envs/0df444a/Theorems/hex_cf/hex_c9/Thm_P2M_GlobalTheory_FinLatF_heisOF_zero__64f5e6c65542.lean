-- Prove2me | Theorems.hex_cf.hex_c9.Thm_P2M_GlobalTheory_FinLatF_heisOF_zero__64f5e6c65542
-- name    : P2M_GlobalTheory_FinLatF_heisOF_zero__64f5e6c65542
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:27:40.038502+00:00
-- url     : https://prove2.me/theorems/cfc9fad1-a8de-5343-bfa3-fc3f3761302f
-- title:
--   P2 M Global Theory Fin Lat F heis OF zero  64f5e6c65542: P2 M Global Theory Fin Lat F heis OF zero  64f5e6c65542
-- statement:
--   The P2 M Global Theory Fin Lat F heis OF zero  64f5e6c65542 construction uses the P2 M Global Theory Fin Lat F heis OF zero  64f5e6c65542 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntAFSmulMemLatOF.lean#L253-L257
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntAFSmulMemLatOF.lean#L253-L257

import Mathlib
import Definitions.hex_ad.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfPartFPlaceIdem
import Definitions.hex_e1.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaFunctionHeisenbergInvariant
import Definitions.hex_61.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergCMRealLineAddNoPhase
import Definitions.hex_2f.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsHeisTrivial
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_20.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntAFSmulMemLatOF
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix Topology
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.IndefR.DatumF MeasureTheory GlobalTheory.FinWeil
open GlobalTheory GlobalTheory.FinLatF
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {nS nT : ℕ}
variable {σ : E →ₐ[F] E} {JS : Matrix (Fin nS) (Fin nS) E} {JT : Matrix (Fin nT) (Fin nT) E}
variable {ξ₀ : E} {ψ : AddChar (AF F) ℂ}

theorem P2M_GlobalTheory_FinLatF_heisOF_zero__64f5e6c65542 (f : WOF F E nS nT → ℂ) : heisOF σ JS JT ξ₀ ψ 0 f = f := by sorry

alias «GlobalTheory».«FinLatF».«heisOF_zero'» := P2M_GlobalTheory_FinLatF_heisOF_zero__64f5e6c65542
