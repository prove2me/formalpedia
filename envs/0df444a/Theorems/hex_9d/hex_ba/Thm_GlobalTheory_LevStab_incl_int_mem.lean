-- Prove2me | Theorems.hex_9d.hex_ba.Thm_GlobalTheory_LevStab_incl_int_mem
-- name    : GlobalTheory.LevStab.incl_int_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:32:16.085048+00:00
-- url     : https://prove2.me/theorems/9dba69cb-312b-52bb-b65f-16a7286efc2f
-- title:
--   Lev Stab: incl int mem
-- statement:
--   The Lev Stab construction uses the incl int mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/GlobLatCompanOfLev.lean#L52-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/GlobLatCompanOfLev.lean#L52-L53

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_97.hex_27.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_ClsCrdEqGlob
import Definitions.hex_07.hex_20.Def_Formalism_LocalToGlobal_LatticeGeometry_GeometryDefinitions_PNeatB
import Definitions.hex_3e.hex_08.Def_Formalism_SharpRestriction_GrowthBounds_ChartedClasses_ToLEInvApply
import Definitions.hex_28.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsSDLatLatK
import Definitions.hex_39.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GlobLatCompanOfLev
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b3.hex_b8.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_Fr_incl_int_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.UG Formalism.L2.Col Formalism.L2.PairingIndexBounds.F Formalism.MainNotions.G.KAat Formalism.L2.Forms Formalism.L2.Ker Formalism.MainNotions Formalism.L2.DIV Formalism.MainNotions.G GlobalTheory.TwU GlobalTheory.TwV
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.LevStab
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {N : ℕ}
local notation "ιA" => Formalism.UG.inclE (F := F) (E := E) (FiniteAdeleRing (𝓞 F) F)

theorem GlobalTheory.LevStab.incl_int_mem (x : 𝓞 E) : ιA (algebraMap (𝓞 E) E x) ∈ Formalism.L2.Herm.intAf F E := by sorry
