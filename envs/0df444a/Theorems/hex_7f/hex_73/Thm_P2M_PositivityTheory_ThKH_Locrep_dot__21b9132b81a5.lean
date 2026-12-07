-- Prove2me | Theorems.hex_7f.hex_73.Thm_P2M_PositivityTheory_ThKH_Locrep_dot__21b9132b81a5
-- name    : P2M_PositivityTheory_ThKH_Locrep_dot__21b9132b81a5
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:20:47.855625+00:00
-- url     : https://prove2.me/theorems/7f7300d9-9224-5777-983d-62ed51909bc6
-- title:
--   P2 M Positivity Theory Th KH Locrep dot  21b9132b81a5: P2 M Positivity Theory Th KH Locrep dot  21b9132b81a5
-- statement:
--   The P2 M Positivity Theory Th KH Locrep dot  21b9132b81a5 construction uses the P2 M Positivity Theory Th KH Locrep dot  21b9132b81a5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/LocalThetaKernels/LocrepAd.lean#L228-L234
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/LocalThetaKernels/LocrepAd.lean#L228-L234

import Definitions.hex_5e.hex_62.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_LocrepSB
import Definitions.hex_7b.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchrodingerTensorEqLocalOfSupportedAt
import Definitions.hex_4c.hex_28.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_WeilRepresentationThetaEquivariance
import Definitions.hex_34.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaDistributionNonzeroAdmissible
import Definitions.hex_96.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaSumAdmissibility
import Definitions.hex_bc.hex_eb.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_LocrepAd
import Theorems.hex_49.hex_97.Thm_GlobalTheory_EmbChart_atPlace_mul_right
import Theorems.hex_fc.hex_50.Thm_GlobalTheory_EmbChart_evFin_atPlace

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKH PositivityTheory.ThKH.Locrep
open scoped Matrix
open NumberField IsDedekindDomain Filter Topology GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.EmbChart (atPlace evFin_atPlace atPlace_mul_right)
variable {F : Type} [Field F] [NumberField F] {κ : Type} (v : Pl F)
variable [Fintype κ]

theorem P2M_PositivityTheory_ThKH_Locrep_dot__21b9132b81a5 (x w : κ → AF F) (y : κ → Fv F v) :
    inA κ v (evA κ v x) ⬝ᵥ w + putA v x y ⬝ᵥ putA v w 0 = x ⬝ᵥ w := by sorry

alias «PositivityTheory».«ThKH».«Locrep».«dot₂» := P2M_PositivityTheory_ThKH_Locrep_dot__21b9132b81a5
