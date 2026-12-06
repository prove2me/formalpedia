-- Prove2me | Theorems.hex_a8.hex_bc.Thm_GlobalTheory_ThetaCplV_finIdem_mul_mem
-- name    : GlobalTheory.ThetaCplV.finIdem_mul_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:39:40.695138+00:00
-- url     : https://prove2.me/theorems/a8bc96ba-b45f-5bd6-b722-acf3c245074b
-- title:
--   Theta Cpl V: fin Idem mul mem
-- statement:
--   The Theta Cpl V construction uses the fin Idem mul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsOpenSubgroupCompactInterFinite.lean#L126-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsOpenSubgroupCompactInterFinite.lean#L126-L150

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_5d.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFundamentalDomainMulRight
import Definitions.hex_a7.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryCompactPreimage
import Definitions.hex_09.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOpenSubgroupCompactInterFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability GlobalTheory.ThetaCplV
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ThetaCplV
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.ThetaCplV.finIdem_mul_mem (C : NonUnitalSubring (AE F E))
    (hC : ∀ r ∈ GlobalTheory.AdelicPointsUnimod.intFin F, ∀ β : 𝓞 E, r ⊗ₜ[F] (β : E) ∈ C) {x : AE F E}
    (hx : x ∈ intFinE F E) : (finIdem F ⊗ₜ[F] (1 : E)) * x ∈ C := by sorry
