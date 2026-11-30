-- Prove2me | Theorems.hex_65.hex_2e.Thm_GlobalTheory_GeoActCompare_TameAB_cFin_idealHat
-- name    : GlobalTheory.GeoActCompare.TameAB.cFin_idealHat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T23:48:39.655476+00:00
-- url     : https://prove2.me/theorems/652e61a0-329d-50b7-834a-2f0521fba70b
-- title:
--   Tame AB: c Fin ideal Hat
-- statement:
--   The Tame AB construction uses the c Fin ideal Hat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TameProductCharacterInverse.lean#L78-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TameProductCharacterInverse.lean#L78-L92

import Mathlib
import Definitions.hex_28.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorResIEqResS
import Definitions.hex_f0.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TameProductCharacterInverse
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj Formalism.IndefR.Lev GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.GeoActCompare
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
noncomputable section
open GlobalTheory GlobalTheory.GeoActCompare GlobalTheory.GeoActCompare.TameAB
variable {D : D7}

theorem GlobalTheory.GeoActCompare.TameAB.cFin_idealHat (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E) {I : Ideal (𝓞 D.host.E)}
    {z : Af D.host.F ⊗[D.host.F] D.host.E}
    (hz : z ∈ LevelLiftConditions.idealHat D (I.map (H.bar : 𝓞 D.host.E →+* 𝓞 D.host.E))) :
    cFin D z ∈ LevelLiftConditions.idealHat D I := by sorry
