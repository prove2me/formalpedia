-- Prove2me | Theorems.hex_7a.hex_de.Thm_PositivityTheory_Rg_Rs_JLatOf_fix_conj
-- name    : PositivityTheory.Rg.Rs.JLatOf.fix_conj
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:03:39.183156+00:00
-- url     : https://prove2.me/theorems/7ade00e5-3071-5b1b-bdfc-7181565eb352
-- title:
--   JLat Of: fix conj
-- statement:
--   The JLat Of construction uses the fix conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/ExponentialNegativity/LatticeReduction/RedApplyCongr.lean#L162-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/ExponentialNegativity/LatticeReduction/RedApplyCongr.lean#L162-L196

import Definitions.hex_34.hex_f8.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_LatticeReduction_LatticeHeightZeroEq
import Definitions.hex_ee.hex_1f.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_ExpNegGlue
import Definitions.hex_50.hex_3b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Tjcosets
import Definitions.hex_9c.hex_34.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_LatticeReduction_RedApplyCongr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Module
open Formalism.UG Formalism.UG.P
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.JLatOf
open PositivityTheory.Rg.Rs
variable {E : Type} [Field E] [NumberField E] {w : HeightOneSpectrum (𝓞 E)} {ϖ : w.adicCompletion E}

theorem PositivityTheory.Rg.Rs.JLatOf.fix_conj (hϖ : IsUnifV E w ϖ) (n : ℕ) (γ : GLint (Fin (n + 1)) (Ov E w))
    (hγ : gmap (tjcosets_red (Ov E w) (n + 1) γ) (H0 (Res E w) n) = H0 (Res E w) n) :
    ∃ γ' : GLint (Fin (n + 1)) (Ov E w),
      (γ : GL (Fin (n + 1)) (w.adicCompletion E)) * dd hϖ (n + 1) 1 = dd hϖ (n + 1) 1 * γ' ∧
      gmap (tjcosets_red (Ov E w) (n + 1) γ') (Submodule.span (Res E w) {e0 (Res E w) n}) =
        Submodule.span (Res E w) {e0 (Res E w) n} := by sorry
