-- Prove2me | Theorems.hex_4d.hex_8f.Thm_GlobalTheory_Mem_Isom_IsoMat_isIsoFrame_Q
-- name    : GlobalTheory.Mem.Isom.IsoMat.isIsoFrame_Q
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T10:41:34.889862+00:00
-- url     : https://prove2.me/theorems/4d8fd4de-d757-5af1-a3a1-cf7f68ec6381
-- title:
--   Iso Mat: is Iso Frame Q
-- statement:
--   The Iso Mat construction uses the is Iso Frame Q property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsCuspidalIsometryTransportHermitian.lean#L88-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsCuspidalIsometryTransportHermitian.lean#L88-L104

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

theorem GlobalTheory.Mem.Isom.IsoMat.isIsoFrame_Q {r : ℕ} {C' : Matrix (Fin V'.rank) (Fin r) D.host.E} (h : IsIsoFrame V' C') :
    IsIsoFrame V (I.Q * C') := by sorry
