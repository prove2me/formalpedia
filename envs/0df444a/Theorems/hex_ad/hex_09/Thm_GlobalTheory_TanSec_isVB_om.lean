-- Prove2me | Theorems.hex_ad.hex_09.Thm_GlobalTheory_TanSec_isVB_om
-- name    : GlobalTheory.TanSec.isVB_om
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-17T22:52:04.202967+00:00
-- url     : https://prove2.me/theorems/ad09094c-9a9a-5e48-b9b6-bcffad51928a
-- title:
--   Tan Sec: is VB om
-- statement:
--   The Tan Sec construction uses the is VB om property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TangentSheafLocalModelBundle.lean#L14-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TangentSheafLocalModelBundle.lean#L14-L33

import Mathlib
import Definitions.hex_a4.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenImmersionChart
import Definitions.hex_2a.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentSectionsFormFrameStatement
import Definitions.hex_72.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentSheafLocalModelBundle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad
open Formalism.MainNotions.DIV.Cons (intO)
set_option autoImplicit false
open GlobalTheory GlobalTheory.TanSec

theorem GlobalTheory.TanSec.isVB_om : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H)
    (Xo : ∀ l : Level H, Moduli Dw l) (p : ℕ) (W : ValuationSubring ℂ) (Y : LocalSystem Xo p W) (i₀ : Idx H p)
    (Z : GlobalTheory.LocM.Mdl Y i₀) (r : ℕ) (x : Fin r → Letter Dw), Function.Bijective x → GlobalTheory.VB.IsVB (GlobalTheory.TanSec.om Z) r := by sorry
