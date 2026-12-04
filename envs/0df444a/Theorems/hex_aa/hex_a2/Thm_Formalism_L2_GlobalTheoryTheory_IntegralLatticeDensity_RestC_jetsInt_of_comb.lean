-- Prove2me | Theorems.hex_aa.hex_a2.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_RestC_jetsInt_of_comb
-- name    : Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestC.jetsInt_of_comb
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T12:16:54.102101+00:00
-- url     : https://prove2.me/theorems/aaa28d7d-2499-5584-bf5b-9b82f681f92f
-- title:
--   Rest C: jets Int of comb
-- statement:
--   The Rest C construction uses the jets Int of comb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/DlAppendSingle.lean#L202-L212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/DlAppendSingle.lean#L202-L212

import Mathlib
import Definitions.hex_23.hex_2a.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IntegralityIffAwayAtD
import Definitions.hex_0b.hex_55.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_DlAppendSingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestC
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Classical

theorem Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestC.jetsInt_of_comb {D : D7} (T : Tor D) (e : FamE D) {N N' : ℕ} {p : ℕ} [Fact p.Prime] (lam : Qbar →+* ℂ_[p])
    (L : Submodule (𝓞 D.host.E) (Fin N → D.host.E)) (L' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E))
    (h1 : ∀ (t : VC D N N') (L₁ : Submodule (𝓞 D.host.E) (Fin N → D.host.E))
      (L₁' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E)), TorsPrime D p (La D T L L') t →
      admitted D N N' L₁ L₁' → EqAt D p L L₁ → EqAt D p L' L₁' →
      JetsInt D lam (YYl D L L') (pSer D lam (U D T t (e N N' L₁ L₁'))))
    (F : MvPowerSeries (D.what₂.Tau × Fin N' × Fin N) ℂ_[p]) (hF : IsComb D T e lam L L' F) :
    JetsInt D lam (YYl D L L') F := by sorry
