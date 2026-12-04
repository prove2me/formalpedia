-- Prove2me | Theorems.hex_bc.hex_eb.Thm_Formalism_L2_SG_TermOp_Vanish_rcm_cay_mem_rset
-- name    : Formalism.L2.SG.TermOp.Vanish.rcm_cay_mem_rset
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T14:35:05.535042+00:00
-- url     : https://prove2.me/theorems/bcebc31a-4d22-551c-82d7-1ca3ae7414e0
-- title:
--   Vanish: rcm cay mem rset
-- statement:
--   The Vanish construction uses the rcm cay mem rset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/RCocompactPfMain.lean#L207-L218
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/RCocompactPfMain.lean#L207-L218

import Mathlib
import Definitions.hex_ff.hex_5b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RCocompactPf
import Definitions.hex_cf.hex_75.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RCocompactPfConj
import Definitions.hex_22.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RCocompactPfMain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.Pf.UnipB Formalism.L2.SG.Pf.Unip
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.TermOp Formalism.L2.SG.TermOp.Vanish
open Formalism.L2.SG.Full
variable {D : D7} {X : HidaSetting D} {u u' : D.what₂.Word} {what₂ rows' : Finset (Submodule (𝓞 D.host.E) (VS D).V)}

theorem Formalism.L2.SG.TermOp.Vanish.rcm_cay_mem_rset (t : GTerm X u u' (X.Fu u) (X.Fu u') what₂ rows') {M : GL (Fin X.B.I.n) X.B.I.E}
    (hx : ∀ v, uMat (t.pt.1 v) = (X.B.I.P v)⁻¹ * (M : Matrix _ _ _).map (X.B.I.φ v) * X.B.I.P v)
    (Z : InfinitePlace X.B.I.F → Matrix (Kap X) (Kap X) ℂ) (hZ : ∀ v, InPat (lvk X) 1 (Z v))
    (hZc : ∀ v, InPat (lvk X) 1 ((Gr X (↑M⁻¹ : Matrix _ _ _)).map (X.B.I.φ v) * Z v *
      (Gr X (M : Matrix _ _ _)).map (X.B.I.φ v)))
    (N : ℕ) (s : X.B.I.Ginf) (hs : ∀ v, Mv X v s = Formalism.L2.SG.Pf.Unip.cay N (Z v)) : s ∈ Rset t := by sorry
