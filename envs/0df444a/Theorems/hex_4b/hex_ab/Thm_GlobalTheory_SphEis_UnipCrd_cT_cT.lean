-- Prove2me | Theorems.hex_4b.hex_ab.Thm_GlobalTheory_SphEis_UnipCrd_cT_cT
-- name    : GlobalTheory.SphEis.UnipCrd.cT_cT
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-08T17:14:12.992143+00:00
-- url     : https://prove2.me/theorems/4bab95d7-7491-50ed-9c29-b0c8c838673e
-- title:
--   Unip Crd: c T c T
-- statement:
--   The Unip Crd construction uses the c T c T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnipotentRadicalPointWithCoords.lean#L77-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnipotentRadicalPointWithCoords.lean#L77-L79

import Mathlib
import Definitions.hex_56.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLv
import Definitions.hex_3e.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryAdelicPointPrescribedFrameImagesStatement
import Definitions.hex_ce.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemIsotropicUnipotentRadicalIffFrameStatement
import Definitions.hex_c9.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnipotentRadicalPointWithCoords
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_c3.hex_23.Thm_GlobalTheory_AutFunCounterexample_cT_cT
import Theorems.hex_46.hex_24.Thm_GlobalTheory_InertIwasawa_cT_cT
import Theorems.hex_d2.hex_c2.Thm_GlobalTheory_UnitaryDoubleCoset_cT_cT

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.EisLine GlobalTheory.SphEis
open GlobalTheory.ResLine (IsHt SemiLat)
open GlobalTheory.Doubling (absE npow)
open Formalism.UG (cT bc)
noncomputable section
open GlobalTheory GlobalTheory.SphEis GlobalTheory.SphEis.UnipCrd
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)

theorem GlobalTheory.SphEis.UnipCrd.cT_cT (h : IsCMExt F E σ) {p q : Type} (M : Matrix p q (AF F ⊗[F] E)) :
    cT (sigR (AF F) σ) (cT (sigR (AF F) σ) M) = M := by sorry
