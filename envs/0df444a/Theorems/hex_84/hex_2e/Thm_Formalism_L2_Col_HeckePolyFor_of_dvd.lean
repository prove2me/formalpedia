-- Prove2me | Theorems.hex_84.hex_2e.Thm_Formalism_L2_Col_HeckePolyFor_of_dvd
-- name    : Formalism.L2.Col.HeckePolyFor.of_dvd
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T10:49:11.160384+00:00
-- url     : https://prove2.me/theorems/842ebf50-91e2-5ef6-b14a-bb9e928909c5
-- title:
--   Hecke Poly For: of dvd
-- statement:
--   The Hecke Poly For construction uses the of dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ColumnsProofs/HFSSplit.lean#L19-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ColumnsProofs/HFSSplit.lean#L19-L23

import Mathlib
import Definitions.hex_d4.hex_6a.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_HFSLin
import Definitions.hex_c4.hex_e3.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_HFSSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Polynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.DIV
variable {K V I : Type} [Field K] [AddCommGroup V] [Module K V]

theorem Formalism.L2.Col.HeckePolyFor.of_dvd {op : I → Module.End K V} {p q : K[X]} (h : HeckePolyFor op p) (hq : q ≠ 0) (hpq : p ∣ q) :
    HeckePolyFor op q := by sorry
