-- Prove2me | Theorems.hex_5a.hex_06.Thm_LateralTheory_E_DescEqvPf_chains_zero_of_initial
-- name    : LateralTheory.E.DescEqvPf.chains_zero_of_initial
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T21:30:32.939135+00:00
-- url     : https://prove2.me/theorems/5a06d9e1-19fe-4986-af83-364ac82f7772
-- title:
--   Desc Eqv Pf: chains zero of initial
-- statement:
--   The Desc Eqv Pf construction uses the chains zero of initial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/DescEqvPf.lean#L46-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/DescEqvPf.lean#L46-L55

import Definitions.hex_4a.hex_7d.Def_Development_EtaleCohomology_EtaleSheaves_ClsBiprodEqZero
import Definitions.hex_02.hex_16.Def_Development_EtaleCohomology_EtaleSheaves_LeafCover2Of
import Definitions.hex_f3.hex_8d.Def_Development_EtaleCohomology_EtaleSheaves_LeafKunEmptyPf
import Definitions.hex_82.hex_1d.Def_Development_EtaleCohomology_EtaleSheaves_DescEqvPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.E LateralTheory.E.DescEqvPf
variable {R : Type} [CommRing R]

theorem LateralTheory.E.DescEqvPf.chains_zero_of_initial (E : Spc) (hE : IsInitial E) (p : ℤ) : IsZero (((chains R).obj E).X p) := by sorry
