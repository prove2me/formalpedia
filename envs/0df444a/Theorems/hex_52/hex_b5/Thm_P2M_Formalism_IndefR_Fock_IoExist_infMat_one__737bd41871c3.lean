-- Prove2me | Theorems.hex_52.hex_b5.Thm_P2M_Formalism_IndefR_Fock_IoExist_infMat_one__737bd41871c3
-- name    : P2M_Formalism_IndefR_Fock_IoExist_infMat_one__737bd41871c3
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:48:43.461587+00:00
-- url     : https://prove2.me/theorems/52b5faae-1290-5660-a819-0140333386bb
-- title:
--   P2 M Formalism Indef R Fock Io Exist inf Mat one  737bd41871c3: P2 M Formalism Indef R Fock Io Exist inf Mat one  737bd41871c3
-- statement:
--   The P2 M Formalism Indef R Fock Io Exist inf Mat one  737bd41871c3 construction uses the P2 M Formalism Indef R Fock Io Exist inf Mat one  737bd41871c3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/IoExist.lean#L339-L344
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/IoExist.lean#L339-L344

import Definitions.hex_bc.hex_e2.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_RealKVCompatU
import Definitions.hex_1f.hex_45.Def_Formalism_LocalToGlobal_IndefiniteReal_FockModel2
import Definitions.hex_89.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ContinuousSplitInv
import Definitions.hex_3f.hex_c4.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_IoExist
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Mult Formalism.IndefR.Links
  Formalism.IndefR.WeilFull Formalism.IndefR.Fock.Exist Matrix
open scoped ComplexOrder
open Formalism Formalism.IndefR Formalism.IndefR.Fock Formalism.IndefR.Fock.IoExist
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {V W : HSp D} {S' : D.what₂.Tau → SPar}

theorem P2M_Formalism_IndefR_Fock_IoExist_infMat_one__737bd41871c3 {θ : InfFam D} (hθ : IsInfFam θ) (V : HSp D) (τ : D.what₂.Tau) :
    infMat D.sp.cm.sig V.gram (θ τ) (1 : GA D V) = 1 := by sorry

alias «Formalism».«IndefR».«Fock».«IoExist».«infMat_one'» := P2M_Formalism_IndefR_Fock_IoExist_infMat_one__737bd41871c3
