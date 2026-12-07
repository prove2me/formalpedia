-- Prove2me | Theorems.hex_d6.hex_75.Thm_GlobalTheory_ArchSchB_sub_at_add
-- name    : GlobalTheory.ArchSchB.sub_at_add
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T13:24:35.541476+00:00
-- url     : https://prove2.me/theorems/d6751a4e-fb83-5adb-9f7d-956ad200faaf
-- title:
--   Arch Sch B: sub at add
-- statement:
--   The Arch Sch B construction uses the sub at add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LagrangianSetSubspace.lean#L35-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LagrangianSetSubspace.lean#L35-L37

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8e.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRel
import Definitions.hex_45.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrPApply
import Definitions.hex_3c.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AtVecMulVecRight
import Definitions.hex_d6.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagrangianSetSubspace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ArchSch GlobalTheory.ArchSchB
noncomputable section
open GlobalTheory GlobalTheory.ArchSchB
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.ArchSchB.sub_at_add {M : Type} [AddCommGroup M] [Module (AF F) M] {x y : M} (hx : At (evI F) x)
    (hy : At (evI F) y) : At (evI F) (x + y) := by sorry
