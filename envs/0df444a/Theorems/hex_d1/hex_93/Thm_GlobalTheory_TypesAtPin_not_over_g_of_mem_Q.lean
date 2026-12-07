-- Prove2me | Theorems.hex_d1.hex_93.Thm_GlobalTheory_TypesAtPin_not_over_g_of_mem_Q
-- name    : GlobalTheory.TypesAtPin.not_over_g_of_mem_Q
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T22:31:36.012495+00:00
-- url     : https://prove2.me/theorems/d1933c47-236a-5308-a1d0-9dd15c886edb
-- title:
--   Types At Pin: not over g of mem Q
-- statement:
--   The Types At Pin construction uses the not over g of mem Q property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/Adm4OfRowsA.lean#L19-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/Adm4OfRowsA.lean#L19-L26

import Mathlib
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_aa.hex_46.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GoodIdempotentFixesOfOnlySeriesOfLabelActs
import Definitions.hex_20.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NotMemPlacesOverOfNeAlt
import Definitions.hex_0a.hex_19.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_BlockCharIntegral
import Definitions.hex_3d.hex_55.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MuIntOfCharTied
import Definitions.hex_e5.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnrAtOfMulLeft
import Definitions.hex_fc.hex_04.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsTrueReadingWithLawsStatement
import Definitions.hex_97.hex_91.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TameRamifiedTypeAtPlaceStatement
import Definitions.hex_8d.hex_79.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TameBlockTypeAtSplitPlaceStatement
import Definitions.hex_39.hex_77.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TameParahoricRepSplitsAsProductStatement
import Definitions.hex_eb.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_BlockTypeVectorIrreducibleSplitsAsProductStatement
import Definitions.hex_ce.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_Adm4OfRowsA
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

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
open GlobalTheory GlobalTheory.TypesAtPin

theorem GlobalTheory.TypesAtPin.not_over_g_of_mem_Q (D : D7) (i : D.nd.Loc) (w : HeightOneSpectrum (𝓞 D.host.E)) (hw : w ∈ D.nd.Q i)
    (k : Fin 2) : w ∉ placesOver D.host.E (D.host.g k) := by sorry
