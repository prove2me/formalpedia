-- Prove2me | Theorems.hex_67.hex_fe.Thm_GlobalTheory_T_levi_action_is_gl_representation
-- name    : GlobalTheory.T.levi_action_is_gl_representation
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:31:27.700657+00:00
-- url     : https://prove2.me/theorems/67feb0c2-0d50-5b9b-8e4b-be9736b27891
-- title:
--   T: levi action is gl representation
-- statement:
--   The T construction uses the levi action is gl representation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/LeviActionIsGlRepresentationStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/LeviActionIsGlRepresentationStatement.lean#L12-L13

import Mathlib
import Definitions.hex_6f.hex_7c.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LeviActionIsGlRepresentation
import Mathlib
import Definitions.hex_53.hex_1a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_Bdy
import Definitions.hex_bb.hex_a3.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LeviActionIsGlRepresentationStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Polynomial
open Formalism.REAL (GlRel KHighest IsWeight qdet Tm qminor)
open CompanionTheory.D.LK (Pos Cn ann cre lift bd cpt allT wt ev)
open CompanionTheory.RgExh CompanionTheory.RgExh.U
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec
open GlobalTheory.CompanionTheory.RgCOBlock
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.levi_action_is_gl_representation : ∀ (n : ℕ) (lev : Fin n → ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] (E : Fin n → Fin n → Module.End ℂ V), Monotone lev → GlRel E → ∀ (x : Cn n V), SuppIn (inU lev) x → ∀ p q r v, lev p = lev q → lev r = lev v → lF E p q (lF E r v x) - lF E r v (lF E p q x) = (if q = r then lF E p v x else 0) - (if v = p then lF E r q x else 0) := by sorry
