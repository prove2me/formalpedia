-- Prove2me | Theorems.hex_d7.hex_83.Thm_P2M_GlobalTheory_Mem_Isom_IsoMat_kap_mem_NI__379e28806883
-- name    : P2M_GlobalTheory_Mem_Isom_IsoMat_kap_mem_NI__379e28806883
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:46:09.980804+00:00
-- url     : https://prove2.me/theorems/d783615b-2a1f-5e75-a28e-5614a1895314
-- title:
--   P2 M Global Theory Mem Isom Iso Mat kap mem NI  379e28806883: P2 M Global Theory Mem Isom Iso Mat kap mem NI  379e28806883
-- statement:
--   The P2 M Global Theory Mem Isom Iso Mat kap mem NI  379e28806883 construction uses the P2 M Global Theory Mem Isom Iso Mat kap mem NI  379e28806883 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsCuspidalIsometryTransportHermitian.lean#L106-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsCuspidalIsometryTransportHermitian.lean#L106-L109

import Mathlib
import Definitions.hex_ec.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousKapSymm
import Definitions.hex_36.hex_30.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_EmbRelExistsUnique
import Definitions.hex_d9.hex_53.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsCuspidalIsometryTransportHermitian
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix Formalism.IndefR.Datum
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Isom GlobalTheory.Mem.Isom.IsoMat
open Formalism.UG (cT cT_mul cT_one)
variable {D : D7} {V V' : HSp D} (I : IsoMat V V')

theorem P2M_GlobalTheory_Mem_Isom_IsoMat_kap_mem_NI__379e28806883 {r : ℕ} {C' : Matrix (Fin V'.rank) (Fin r) D.host.E} {x : GA D V} (hx : x ∈ NI V (I.Q * C')) :
    I.kap x ∈ NI V' C' := by sorry

alias «GlobalTheory».«Mem».«Isom».«IsoMat».«kap_mem_NI'» := P2M_GlobalTheory_Mem_Isom_IsoMat_kap_mem_NI__379e28806883
