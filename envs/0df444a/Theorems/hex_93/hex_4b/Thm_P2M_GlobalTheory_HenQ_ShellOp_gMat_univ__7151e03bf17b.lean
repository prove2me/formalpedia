-- Prove2me | Theorems.hex_93.hex_4b.Thm_P2M_GlobalTheory_HenQ_ShellOp_gMat_univ__7151e03bf17b
-- name    : P2M_GlobalTheory_HenQ_ShellOp_gMat_univ__7151e03bf17b
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-19T00:45:35.693594+00:00
-- url     : https://prove2.me/theorems/934b2e1a-4719-5b5f-8535-4ddc5d17bcbf
-- title:
--   P2 M Global Theory Hen Q Shell Op g Mat univ  7151e03bf17b: P2 M Global Theory Hen Q Shell Op g Mat univ  7151e03bf17b
-- statement:
--   The P2 M Global Theory Hen Q Shell Op g Mat univ  7151e03bf17b construction uses the P2 M Global Theory Hen Q Shell Op g Mat univ  7151e03bf17b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValuationDetEqOne.lean#L61-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValuationDetEqOne.lean#L61-L67

import Mathlib
import Definitions.hex_39.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LocPoly
import Definitions.hex_af.hex_10.Def_GroundTheory_AutomorphicForms_MacdonaldWhittakerHecke
import Definitions.hex_9e.hex_1b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SmoothRepresentationsGL_SphDict
import Definitions.hex_b6.hex_5f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SmoothRepresentationsGL_MemIffLocal
import Definitions.hex_02.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralCosetsDetFiniteSum
import Definitions.hex_9f.hex_7b.Def_Formalism_ArtinHasse_ArtinHasseProofs_SymmSeries
import Definitions.hex_ca.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationDetEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Polynomial MeasureTheory GroundTheory.Automorphic UpperTheory.V.Af GlobalTheory.HenQ
open scoped ValuativeRel Pointwise
open GlobalTheory GlobalTheory.HenQ GlobalTheory.HenQ.ShellOp
open GroundTheory.Automorphic.Spherical GLnLocal Iwasawa HeckeAlgebra
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n : ℕ}

theorem P2M_GlobalTheory_HenQ_ShellOp_gMat_univ__7151e03bf17b (c : Pairs (Finset.univ : Finset (Fin n)) → 𝓀[F]) :
    gMat Finset.univ c = torusPow F n (fun _ => 1) := by sorry

alias «GlobalTheory».«HenQ».«ShellOp».«gMat_univ'» := P2M_GlobalTheory_HenQ_ShellOp_gMat_univ__7151e03bf17b
