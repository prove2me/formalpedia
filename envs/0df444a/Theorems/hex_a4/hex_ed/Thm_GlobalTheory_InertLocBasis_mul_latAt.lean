-- Prove2me | Theorems.hex_a4.hex_ed.Thm_GlobalTheory_InertLocBasis_mul_latAt
-- name    : GlobalTheory.InertLocBasis.mul_latAt
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T17:53:27.393536+00:00
-- url     : https://prove2.me/theorems/a4ed36a8-2ed5-560d-a45c-d2f4e9db5fd9
-- title:
--   Inert Loc Basis: mul lat At
-- statement:
--   The Inert Loc Basis construction uses the mul lat At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFrameAdelicLatticeAtFinitePlaceOfInert.lean#L143-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFrameAdelicLatticeAtFinitePlaceOfInert.lean#L143-L156

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_1c.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_XmApply
import Definitions.hex_6b.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrameAdelicLatticeAtFinitePlaceOfInert
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc
open scoped TensorProduct Matrix
noncomputable section
open GlobalTheory GlobalTheory.InertLocBasis
open GlobalTheory.InertSph
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.InertLocBasis.mul_latAt {n : ℕ} (X : Spc F E n) {v : Pl F} {s : AE F E}
    (hs : s ∈ AddSubgroup.closure (genAt F E v)) {z : Fin n → AE F E} (hz : z ∈ GlobalTheory.InertSph.latAt X v) :
    (fun i => s * z i) ∈ GlobalTheory.InertSph.latAt X v := by sorry
