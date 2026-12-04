-- Prove2me | Theorems.hex_76.hex_46.Thm_PositivityTheory_Rg_Sw_HSt_HolTPf_zOf_nm
-- name    : PositivityTheory.Rg.Sw.HSt.HolTPf.zOf_nm
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T02:08:38.161266+00:00
-- url     : https://prove2.me/theorems/76468605-8058-57dd-ad52-646eb2b0e058
-- title:
--   Hol TPf: z Of nm
-- statement:
--   The Hol TPf construction uses the z Of nm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/CayleyCosetSums/ZOfSurjBdd.lean#L27-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/CayleyCosetSums/ZOfSurjBdd.lean#L27-L34

import Definitions.hex_38.hex_5e.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_HolTBase
import Definitions.hex_fb.hex_84.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_ZOfSurjBdd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ComplexOrder
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.HSt PositivityTheory.Rg.Sw.HSt.HolTPf
open PositivityTheory.Rg.Sw PositivityTheory.SiegelWeilFormula PositivityTheory.Rg.Sw.AbsSt PositivityTheory.Rg.Sw.LVs.HolB
variable {n : ℕ}

theorem PositivityTheory.Rg.Sw.HSt.HolTPf.zOf_nm {X a b : Matrix (Fin n) (Fin n) ℂ} (hX : X.IsHermitian) (hab : a * b = 1) (hba : b * a = 1) :
    zOf (mkGR (nU X * mab a b) (inG_nm hX hba)) = X + Complex.I • (a * aᴴ) := by sorry
