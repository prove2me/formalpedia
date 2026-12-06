-- Prove2me | Theorems.hex_4d.hex_0a.Thm_GlobalTheory_AdelicLocalPoint_cut_sub_one
-- name    : GlobalTheory.AdelicLocalPoint.cut_sub_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T22:48:22.707653+00:00
-- url     : https://prove2.me/theorems/4d0a7bc7-1027-56da-965b-5d8c237d0d92
-- title:
--   Adelic Local Point: cut sub one
-- statement:
--   The Adelic Local Point construction uses the cut sub one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryFiniteAdeleLocalApproximation.lean#L104-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryFiniteAdeleLocalApproximation.lean#L104-L107

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_1b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatAtVAtStable
import Definitions.hex_43.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryFiniteAdeleLocalApproximation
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
noncomputable section
open GlobalTheory GlobalTheory.AdelicLocalPoint
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.AdelicLocalPoint.cut_sub_one {S ι : Type} [CommRing S] [Fintype ι] [DecidableEq ι] (ε : S) (A : Matrix ι ι S) :
    cut ε A - 1 = ε • (A - 1) := by sorry
