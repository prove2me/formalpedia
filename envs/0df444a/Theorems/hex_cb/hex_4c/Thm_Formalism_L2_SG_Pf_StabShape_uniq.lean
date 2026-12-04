-- Prove2me | Theorems.hex_cb.hex_4c.Thm_Formalism_L2_SG_Pf_StabShape_uniq
-- name    : Formalism.L2.SG.Pf.StabShape.uniq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T13:40:55.451241+00:00
-- url     : https://prove2.me/theorems/cb4c1ecc-8d75-574b-8648-5b42103ab596
-- title:
--   Stab Shape: uniq
-- statement:
--   The Stab Shape construction uses the uniq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/StabilizerIndexVolumes/StabLoc.lean#L317-L397
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/StabilizerIndexVolumes/StabLoc.lean#L317-L397

import Mathlib
import Definitions.hex_96.hex_bc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_PairVal
import Definitions.hex_59.hex_12.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_CntLocal
import Definitions.hex_69.hex_18.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_StabLoc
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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.StabShape
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups
open Formalism.L2.SG.PairVal Formalism.L2.SG.CntLocal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (δ : ∀ p : PlF D, (D.s.atP p).Fp)
  (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep)
variable (u u' : D.what₂.Word)

theorem Formalism.L2.SG.Pf.StabShape.uniq {p : PlF D} (hA : Agree δ M p) (a b : MatR D) (ha : IsLoUni a) (hb : IsUpUni b)
    (l ρ : Matrix (Fin (D.R.rS + 1)) (Fin (D.R.rS + 1)) (D.s.atP p).Ep) (hl : ∀ i, l i i = 1) (hρ : ∀ i, ρ i i = 1)
    (h : ∀ Z : MatZ D, ZZP (M := M) δ u u' p (ZhatOM (a * ZhatOM Z * b)) = l * ZZP (M := M) δ u u' p Z * ρ) :
    l = lOf δ M p a b ∧ ρ = ρOf δ M p a b := by sorry
