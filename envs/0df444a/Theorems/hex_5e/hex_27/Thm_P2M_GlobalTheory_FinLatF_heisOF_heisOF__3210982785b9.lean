-- Prove2me | Theorems.hex_5e.hex_27.Thm_P2M_GlobalTheory_FinLatF_heisOF_heisOF__3210982785b9
-- name    : P2M_GlobalTheory_FinLatF_heisOF_heisOF__3210982785b9
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T00:47:31.86739+00:00
-- url     : https://prove2.me/theorems/5e27649b-cc39-585f-a89b-129e203b8937
-- title:
--   P2 M Global Theory Fin Lat F heis OF heis OF  3210982785b9: P2 M Global Theory Fin Lat F heis OF heis OF  3210982785b9
-- statement:
--   The P2 M Global Theory Fin Lat F heis OF heis OF  3210982785b9 construction uses the P2 M Global Theory Fin Lat F heis OF heis OF  3210982785b9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntAFSmulMemLatOF.lean#L244-L251
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntAFSmulMemLatOF.lean#L244-L251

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

theorem P2M_GlobalTheory_FinLatF_heisOF_heisOF__3210982785b9 (u y : WOF F E nS nT) (f : WOF F E nS nT → ℂ) :
    heisOF σ JS JT ξ₀ ψ u (heisOF σ JS JT ξ₀ ψ y f) =
      ψ (symplOHF σ JS JT ξ₀ u y) • heisOF σ JS JT ξ₀ ψ (u + y) f := by sorry

alias «GlobalTheory».«FinLatF».«heisOF_heisOF'» := P2M_GlobalTheory_FinLatF_heisOF_heisOF__3210982785b9
