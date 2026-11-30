-- Prove2me | Theorems.hex_88.hex_1c.Thm_LateralTheory_E_SecondDegreeKilling_Nbhd_resY_comp
-- name    : LateralTheory.E.SecondDegreeKilling.Nbhd.resY_comp
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T22:37:37.620635+00:00
-- url     : https://prove2.me/theorems/881cf92a-d363-59e1-ae39-28ca5393841d
-- title:
--   Nbhd: res Y comp
-- statement:
--   The Nbhd construction uses the res Y comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SecondDegreeKilling/LeafKill2Of.lean#L15-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SecondDegreeKilling/LeafKill2Of.lean#L15-L21

import Definitions.hex_2f.hex_64.Def_Development_EtaleCohomology_EtaleSheaves_SecondDegreeKilling
import Definitions.hex_c0.hex_ae.Def_Development_EtaleCohomology_EtaleSheaves_SecondDegreeKilling_HkpullComp
import Definitions.hex_c5.hex_16.Def_Development_EtaleCohomology_EtaleSheaves_SecondDegreeKilling_LeafKill2Of
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.SecondDegreeKilling LateralTheory.E.SecondDegreeKilling.Nbhd
open LateralTheory.E.E4 LateralTheory.E.LeafGhostCut LateralTheory.E.EtaleTopologySheaves LateralTheory.E.LeafDegCut LateralTheory.E.SecondDegreeKilling.Comp

theorem LateralTheory.E.SecondDegreeKilling.Nbhd.resY_comp {Y B : Scheme.{0}} (p : Y ⟶ B) {U U' U'' : B.Etale} (c : U'' ⟶ U') (a : U' ⟶ U) :
    resY p (c ≫ a) = resY p c ≫ resY p a := by sorry
