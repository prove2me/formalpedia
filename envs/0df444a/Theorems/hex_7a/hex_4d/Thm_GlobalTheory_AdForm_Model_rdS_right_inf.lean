-- Prove2me | Theorems.hex_7a.hex_4d.Thm_GlobalTheory_AdForm_Model_rdS_right_inf
-- name    : GlobalTheory.AdForm.Model.rdS_right_inf
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T12:13:21.201152+00:00
-- url     : https://prove2.me/theorems/7a4d9cc0-7de2-56aa-857a-9477cc8313ca
-- title:
--   Model: rd S right inf
-- statement:
--   The Model construction uses the rd S right inf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/ChartNonempty.lean#L140-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/ChartNonempty.lean#L140-L144

import Mathlib
import Definitions.hex_a6.hex_93.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_MidChart
import Definitions.hex_89.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ChartNonempty
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Forms Formalism.UG
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.AdForm GlobalTheory.AdForm.Model
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable (θ : InfFam D) (V : HSp D) {n : ℕ} (hn : V.rank = n)
variable {T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 D.host.F))}
  (S : StepLevel D.host.F D.host.E (sigD D) (V.gram.reindex (finCongr hn) (finCongr hn)) T f bad) {cl : Type}
  (yc : cl → UPts (sigD D) (V.gram.reindex (finCongr hn) (finCongr hn)) (FiniteAdeleRing (𝓞 D.host.F) D.host.F))

theorem GlobalTheory.AdForm.Model.rdS_right_inf (ψ : cl → Frames (gramC (V.gram.reindex (finCongr hn) (finCongr hn)) (embT D)) → ℂ)
    (y : Frames (gramC _ (embT D))) (g k : GA D V) (hk : finM V hn k = 1) :
    rdS θ V hn S yc ψ y (g * k) = rdS θ V hn S yc ψ (trFr θ V hn k y) g := by sorry
