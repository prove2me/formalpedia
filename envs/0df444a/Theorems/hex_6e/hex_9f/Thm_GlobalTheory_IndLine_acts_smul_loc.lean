-- Prove2me | Theorems.hex_6e.hex_9f.Thm_GlobalTheory_IndLine_acts_smul_loc
-- name    : GlobalTheory.IndLine.acts_smul_loc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T13:52:58.447676+00:00
-- url     : https://prove2.me/theorems/6e9f473d-c11e-5bee-b37a-1713339beaa8
-- title:
--   Ind Line: acts smul loc
-- statement:
--   The Ind Line construction uses the acts smul loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/H1SplitConfigBRealPlaces.lean#L38-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/H1SplitConfigBRealPlaces.lean#L38-L50

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_41.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndLineInf
import Definitions.hex_c3.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PairsOfSquareTriple
import Definitions.hex_be.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExistsStatement
import Definitions.hex_8d.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAtAlt
import Definitions.hex_e4.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IwasawaDecompNonsplitPlaceStatement
import Definitions.hex_6b.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviMaximalCompactExistsStatement
import Definitions.hex_35.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactFixesVacuumNonsplitStatement
import Definitions.hex_92.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalThetaNonsplitInvariantStatement
import Definitions.hex_f1.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_H1SplitConfigBRealPlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndLine
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.IndLine.acts_smul_loc {κ : Type} [Fintype κ] {v : Pl F} (T : Module.End ℂ ((κ → AF F) → ℂ))
    {φ φ₁ : (κ → Fv F v) → ℂ} (h : Acts (evFin F v) T φ φ₁) (c : ℂ) :
    Acts (evFin F v) T (c • φ) (c • φ₁) := by sorry
