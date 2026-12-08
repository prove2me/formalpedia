-- Prove2me | Theorems.hex_b8.hex_fd.Thm_GlobalTheory_Fam_not_badPrime_base
-- name    : GlobalTheory.Fam.not_badPrime_base
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-08T01:53:31.294638+00:00
-- url     : https://prove2.me/theorems/b8fda2e0-3378-55b0-9b4f-63c98ed80d8e
-- title:
--   Fam: not bad Prime base
-- statement:
--   The Fam construction uses the not bad Prime base property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/NotBadPrimeBase.lean#L311-L316
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/NotBadPrimeBase.lean#L311-L316

import Mathlib
import Definitions.hex_72.hex_50.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_UnitRatio
import Definitions.hex_86.hex_88.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_CxTiesOf
import Definitions.hex_cb.hex_7d.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TopFormula
import Definitions.hex_2c.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_NotBadPrimeBase
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option genSizeOfSpec false
set_option genInjectivity false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.L2.Forms MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SeeSaw
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Fam
variable {D : D7}
open GlobalTheory.MiS
variable {L : SizeData₂ D} {hT : GatTies D} {Gi : Formalism.MainNotions.G.Inst D L} {Gl : Formalism.MainNotions.G.LatInst D} {Kc : Formalism.MainNotions.G.Consts}
  {Yd : DivX D} {cX : ExtraC} {ex : Extra D L hT Gi Gl Kc Yd cX} (W : RealPack ex)
variable {W} {u : D.what₂.Word} (f : FamCh W u)

theorem GlobalTheory.Fam.not_badPrime_base (W : RealPack ex) (u : D.what₂.Word) (p : ℕ) : ¬ badPrime W u W.P.A3.A.μ0 p := by sorry
