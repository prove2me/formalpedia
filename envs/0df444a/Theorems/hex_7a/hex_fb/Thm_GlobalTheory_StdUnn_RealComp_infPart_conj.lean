-- Prove2me | Theorems.hex_7a.hex_fb.Thm_GlobalTheory_StdUnn_RealComp_infPart_conj
-- name    : GlobalTheory.StdUnn.RealComp.infPart_conj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T18:09:57.413893+00:00
-- url     : https://prove2.me/theorems/7afbcb04-8ec8-55fe-9a9c-1a2b2eb0547d
-- title:
--   Real Comp: inf Part conj
-- statement:
--   The Real Comp construction uses the inf Part conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExtensionAdeleRealComponentsCmType.lean#L63-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExtensionAdeleRealComponentsCmType.lean#L63-L67

import Mathlib
import Definitions.hex_c3.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HalfData
import Definitions.hex_96.hex_4e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__SiegelWeilUnitaryConvergent_6cdf70ad939a5ece
import Definitions.hex_31.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCompactAdele
import Definitions.hex_a9.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsCMFamHost
import Definitions.hex_cb.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExtensionAdeleRealComponentsCmType
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ComplexConjugate TensorProduct ContDiff
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.Core.Rk.SWLaw GlobalTheory.Core.Rk.SW GlobalTheory.StdUnn
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.StdUnn GlobalTheory.StdUnn.RealComp
variable {D : D7}

theorem GlobalTheory.StdUnn.RealComp.infPart_conj (z : AE D) : infPart D (cA D z) = sigR (Ainf D.host.F) D.sp.cm.sig (infPart D z) := by sorry
