-- Prove2me | Theorems.hex_93.hex_62.Thm_P2M_PositivityTheory_CW_HilbertSchmidtSqEq__hs2_eq_830a78a50025
-- name    : P2M_PositivityTheory_CW_HilbertSchmidtSqEq__hs2_eq_830a78a50025
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:52:39.004561+00:00
-- url     : https://prove2.me/theorems/9362da8c-4bf6-5a62-9b42-37af58e7911e
-- title:
--   P2 M Positivity Theory CW Hilbert Schmidt Sq Eq  hs2 eq 830a78a50025: P2 M Positivity Theory CW Hilbert Schmidt Sq Eq  hs2 eq 830a78a50025
-- statement:
--   The P2 M Positivity Theory CW Hilbert Schmidt Sq Eq  hs2 eq 830a78a50025 construction uses the P2 M Positivity Theory CW Hilbert Schmidt Sq Eq  hs2 eq 830a78a50025 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/CasselmanWallach/EigenspacesOrthogonal.lean#L13-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/CasselmanWallach/EigenspacesOrthogonal.lean#L13-L13

import Definitions.hex_8d.hex_31.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_SmoothSeminormAndSobolevBounds
import Definitions.hex_e3.hex_80.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_EigenspacesOrthogonal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.TypeSum
open ReciprocityTheory.ChartRestriction.DS (actM casimirK)
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.CW
open PositivityTheory.CW.HilbertSchmidtSqEq₂

theorem P2M_PositivityTheory_CW_HilbertSchmidtSqEq__hs2_eq_830a78a50025 {n : ℕ} (g : Matrix (Fin n) (Fin n) ℂ) : hs2 g = hs g := by sorry

alias «PositivityTheory».«CW».«HilbertSchmidtSqEq₂».«hs2_eq» := P2M_PositivityTheory_CW_HilbertSchmidtSqEq__hs2_eq_830a78a50025
