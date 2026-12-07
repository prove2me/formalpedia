-- Prove2me | Theorems.hex_b5.hex_4d.Thm_GlobalTheory_IntegralAE_eventually_partFin_mem
-- name    : GlobalTheory.IntegralAE.eventually_partFin_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T20:53:17.074755+00:00
-- url     : https://prove2.me/theorems/b54d2e09-ddbb-5581-90d4-05fc3caacd31
-- title:
--   Integral AE: eventually part Fin mem
-- statement:
--   The Integral AE construction uses the eventually part Fin mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EventuallyMemMaximalCompact.lean#L41-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EventuallyMemMaximalCompact.lean#L41-L76

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_cd.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExists
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_e5.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAlgebraicInt
import Definitions.hex_21.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyMemMaximalCompact
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open GlobalTheory GlobalTheory.IntegralAE
open GlobalTheory.InertSph (latAt)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {d : ℕ}

theorem GlobalTheory.IntegralAE.eventually_partFin_mem (W : Spc F E d) (hL : W.L.IsLattice E) (x : Fin d → AE F E) :
    ∀ᶠ v in cofinite, partFin v x ∈ latAt W v := by sorry
