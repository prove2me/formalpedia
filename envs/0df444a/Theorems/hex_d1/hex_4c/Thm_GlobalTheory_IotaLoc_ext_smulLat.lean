-- Prove2me | Theorems.hex_d1.hex_4c.Thm_GlobalTheory_IotaLoc_ext_smulLat
-- name    : GlobalTheory.IotaLoc.ext_smulLat
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T06:41:39.76872+00:00
-- url     : https://prove2.me/theorems/d14cb6a2-b285-584b-9402-234fba40aee7
-- title:
--   Iota Loc: ext smul Lat
-- statement:
--   The Iota Loc construction uses the ext smul Lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IdentificationCompatPassesToLocalCongruence.lean#L70-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IdentificationCompatPassesToLocalCongruence.lean#L70-L84

import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_50.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegersDenseLocalIntegersModGStatement
import Definitions.hex_c4.hex_02.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIntegerOneModGAtPlaceZeroElsewhereStatement
import Definitions.hex_10.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsGlobalVectorCongruentLocalOrthogonalStatement
import Definitions.hex_f8.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalGlobalCongruenceLatticeTypedPlaceStatement
import Definitions.hex_de.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IdentificationCompatPassesToLocalCongruence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc Formalism.L2.SG.TermDef GlobalTheory.LocOver
open scoped Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.IotaLoc
variable {D : D7}

theorem GlobalTheory.IotaLoc.ext_smulLat (Z : LocDat D) (p : PlF D) {β : (VS D).V ≃ₗ[D.host.E] (VS D).V}
    {g : Vp D p ≃ₗ[(D.s.atP p).Ep] Vp D p} (hg : Ext p β g) {Λ : Submodule (𝓞 D.host.E) (VS D).V}
    (hβΛ : Formalism.HermitianLatticesTheory.gmap β Λ = Λ) (c : (D.s.atP p).Ep) {v : Vp D p}
    (hv : v ∈ (locH Z p).smulLat c (lattice₂ D Z.M p Λ)) : g v ∈ (locH Z p).smulLat c (lattice₂ D Z.M p Λ) := by sorry
