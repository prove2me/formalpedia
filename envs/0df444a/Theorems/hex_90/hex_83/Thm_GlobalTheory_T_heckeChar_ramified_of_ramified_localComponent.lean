-- Prove2me | Theorems.hex_90.hex_83.Thm_GlobalTheory_T_heckeChar_ramified_of_ramified_localComponent
-- name    : GlobalTheory.T.heckeChar_ramified_of_ramified_localComponent
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T02:20:25.181066+00:00
-- url     : https://prove2.me/theorems/908384c5-33d2-541e-8c24-bddb23cdf3d9
-- title:
--   T: hecke Char ramified of ramified local Component
-- statement:
--   The T construction uses the hecke Char ramified of ramified local Component property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HeckeCharRamifiedOfRamifiedLocalComponentStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HeckeCharRamifiedOfRamifiedLocalComponentStatement.lean#L8-L9

import Mathlib
import Definitions.hex_96.hex_88.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeCharRamifiedOfRamifiedLocalComponent
import Mathlib
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_b4.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeCharRamifiedOfRamifiedLocalComponentStatement
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.HeightCounting GlobalTheory.RowTie GlobalTheory.SplitRead GlobalTheory.NPin
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.heckeChar_ramified_of_ramified_localComponent : ∀ (E : Type) [Field E] [NumberField E] (χ : HChar E) (w : HeightOneSpectrum (𝓞 E)) (ξ : (w.adicCompletion E)ˣ →* ℂˣ), IsComp χ w ξ → ¬ GlobalTheory.SplitWeil.IsUnram ξ → ¬ χ.UnrAt w := by sorry
