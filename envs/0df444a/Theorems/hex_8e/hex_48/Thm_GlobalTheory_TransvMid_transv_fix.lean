-- Prove2me | Theorems.hex_8e.hex_48.Thm_GlobalTheory_TransvMid_transv_fix
-- name    : GlobalTheory.TransvMid.transv_fix
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-07T21:06:32.963601+00:00
-- url     : https://prove2.me/theorems/8e485e41-e7a6-513c-88c6-17f5d873e874
-- title:
--   Transv Mid: transv fix
-- statement:
--   The Transv Mid construction uses the transv fix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsTransvectionFixingFirstVectorsSum.lean#L81-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsTransvectionFixingFirstVectorsSum.lean#L81-L85

import Definitions.hex_97.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_KerBF
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_fd.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsTransvectionFixingFirstVectorsSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Unf
noncomputable section
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.TransvMid
open GlobalTheory.IndefiniteRowSideFullHecke.TransvectionAction
variable {D : D7}
variable {V V₀ : HSp D} {ρ : ℕ} (d : HypDec V V₀ ρ)

theorem GlobalTheory.TransvMid.transv_fix {w v : VA V} {u : GA D V} (hu : IsTransv V w v u) {y : VA V} (hv : form V y v = 0)
    (hw : form V y w = 0) : mt V u *ᵥ y = y := by sorry
