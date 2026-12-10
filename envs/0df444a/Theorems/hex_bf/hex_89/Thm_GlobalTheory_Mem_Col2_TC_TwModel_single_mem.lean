-- Prove2me | Theorems.hex_bf.hex_89.Thm_GlobalTheory_Mem_Col2_TC_TwModel_single_mem
-- name    : GlobalTheory.Mem.Col2.TC.TwModel.single_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T09:38:57.231888+00:00
-- url     : https://prove2.me/theorems/bf8981fa-6ffb-5424-8933-1b410404a20e
-- title:
--   Tw Model: single mem
-- statement:
--   The Tw Model construction uses the single mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/TwistedLevelExtension.lean#L97-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/TwistedLevelExtension.lean#L97-L113

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_e7.hex_93.Def_Formalism_LocalToGlobal_Columns_KOneCharacterTrivialNearOne
import Definitions.hex_16.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ProdAbsNormDivsDvd
import Definitions.hex_78.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsTwIffCanonEq
import Definitions.hex_93.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsOkPins
import Definitions.hex_57.hex_01.Def_Formalism_LocalToGlobal_Columns_ChainTwKer
import Definitions.hex_d6.hex_98.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertAtLeCongN
import Definitions.hex_26.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinAfMemIntUIff
import Definitions.hex_d9.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TwistedLevelExtension
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_7b.hex_6b.Thm_GlobalTheory_GalTheta_IsTr_single
import Theorems.hex_9f.hex_e6.Thm_GlobalTheory_Mem_Col2_ThetaVec_single_mem
import Theorems.hex_36.hex_ff.Thm_GlobalTheory_TriangleRows_single_mem
import Theorems.hex_53.hex_69.Thm_GlobalTheory_UnRep_StdInhab_single_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.TC.TwModel
open NumberField IsDedekindDomain _root_.Formalism.BasicNotions _root_.Formalism.L2.Col _root_.Formalism.L2.DIV
variable {E : Type} [Field E] [NumberField E] [StarRing E] (P : HeightOneSpectrum (𝓞 E))

theorem GlobalTheory.Mem.Col2.TC.TwModel.single_mem {n : ℕ} {a b : Fin n} (e : ℕ → ℤ) (he : e a ≤ e b) {x : Sp E n}
    (hx : x ∈ LocE.sclLat P (qOf P) n e) : (Pi.single a (x b) : Sp E n) ∈ LocE.sclLat P (qOf P) n e := by sorry
