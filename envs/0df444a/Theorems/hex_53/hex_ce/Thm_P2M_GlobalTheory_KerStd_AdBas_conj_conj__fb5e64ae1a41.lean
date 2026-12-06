-- Prove2me | Theorems.hex_53.hex_ce.Thm_P2M_GlobalTheory_KerStd_AdBas_conj_conj__fb5e64ae1a41
-- name    : P2M_GlobalTheory_KerStd_AdBas_conj_conj__fb5e64ae1a41
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:46:41.49891+00:00
-- url     : https://prove2.me/theorems/53cef495-a8e9-55a1-ae2c-0e5d8453dd3c
-- title:
--   P2 M Global Theory Ker Std Ad Bas conj conj  fb5e64ae1a41: P2 M Global Theory Ker Std Ad Bas conj conj  fb5e64ae1a41
-- statement:
--   The P2 M Global Theory Ker Std Ad Bas conj conj  fb5e64ae1a41 construction uses the P2 M Global Theory Ker Std Ad Bas conj conj  fb5e64ae1a41 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsStandardBasesLatticeAtPlaceOfAdaptedBases.lean#L15-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsStandardBasesLatticeAtPlaceOfAdaptedBases.lean#L15-L20

import Mathlib
import Definitions.hex_ec.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_StdBases
import Definitions.hex_06.hex_6e.Def_Formalism_LocalToGlobal_KernelLattices_AdaptedEnt
import Definitions.hex_19.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsRBasisOfLocBasis
import Definitions.hex_4e.hex_64.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormTauEmbPosPlConjEq
import Definitions.hex_0f.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PartnerPlaceInvolutiveNormConjEqStatement
import Definitions.hex_4c.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsStandardBasesLatticeAtPlaceOfAdaptedBases
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.TaylorLogMetric GlobalTheory.KerStd Classical
noncomputable section
open GlobalTheory GlobalTheory.KerStd GlobalTheory.KerStd.AdBas
variable {D : D7}

theorem P2M_GlobalTheory_KerStd_AdBas_conj_conj__fb5e64ae1a41 (x : D.host.E) : D.host.conj (D.host.conj x) = x := by sorry

alias «GlobalTheory».«KerStd».«AdBas».«conj_conj'» := P2M_GlobalTheory_KerStd_AdBas_conj_conj__fb5e64ae1a41
