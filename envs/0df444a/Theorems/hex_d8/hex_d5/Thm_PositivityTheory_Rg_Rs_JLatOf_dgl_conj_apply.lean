-- Prove2me | Theorems.hex_d8.hex_d5.Thm_PositivityTheory_Rg_Rs_JLatOf_dgl_conj_apply
-- name    : PositivityTheory.Rg.Rs.JLatOf.dgl_conj_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:03:00.746497+00:00
-- url     : https://prove2.me/theorems/d8d58626-6a36-51e5-a257-1a8479da6485
-- title:
--   JLat Of: dgl conj apply
-- statement:
--   The JLat Of construction uses the dgl conj apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/ExponentialNegativity/LatticeReduction/RedApplyCongr.lean#L41-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/ExponentialNegativity/LatticeReduction/RedApplyCongr.lean#L41-L45

import Definitions.hex_34.hex_f8.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_LatticeReduction_LatticeHeightZeroEq
import Definitions.hex_ee.hex_1f.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_ExpNegGlue
import Definitions.hex_50.hex_3b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Tjcosets
import Definitions.hex_9c.hex_34.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_LatticeReduction_RedApplyCongr
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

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

theorem PositivityTheory.Rg.Rs.JLatOf.dgl_conj_apply {L : Type} [Field L] {N : ℕ} (f h : Fin N → L) (hf : ∀ i, f i ≠ 0) (hh : ∀ i, h i ≠ 0)
    (A : GL (Fin N) L) (a b : Fin N) :
    ((dgl f hf * A * dgl h hh : GL (Fin N) L) : Matrix (Fin N) (Fin N) L) a b = f a * (A : Matrix (Fin N) (Fin N) L) a b * h b := by sorry
