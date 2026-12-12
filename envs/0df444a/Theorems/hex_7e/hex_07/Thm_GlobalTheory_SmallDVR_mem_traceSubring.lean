-- Prove2me | Theorems.hex_7e.hex_07.Thm_GlobalTheory_SmallDVR_mem_traceSubring
-- name    : GlobalTheory.SmallDVR.mem_traceSubring
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T07:44:08.444042+00:00
-- url     : https://prove2.me/theorems/7e071b98-38fc-5ebc-aee8-29cecc9a308a
-- title:
--   Small DVR: mem trace Subring
-- statement:
--   The Small DVR construction uses the mem trace Subring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCountableCompleteDvrExtension.lean#L16-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCountableCompleteDvrExtension.lean#L16-L17

import Mathlib
import Definitions.hex_7b.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OfRingHom
import Definitions.hex_1c.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCdvrMkLeContinuum
import Definitions.hex_5b.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCountableCompleteDvrExtension
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.BdDim GlobalTheory.SiegelTor GlobalTheory.ZM GlobalTheory.CM GlobalTheory.Models
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.SmallDVR
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]

theorem GlobalTheory.SmallDVR.mem_traceSubring {K₀ : Subfield (FractionRing V)} {x : V} :
    x ∈ traceSubring K₀ ↔ algebraMap V (FractionRing V) x ∈ K₀ := by sorry
