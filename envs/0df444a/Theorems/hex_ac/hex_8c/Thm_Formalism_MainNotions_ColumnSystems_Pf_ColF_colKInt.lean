-- Prove2me | Theorems.hex_ac.hex_8c.Thm_Formalism_MainNotions_ColumnSystems_Pf_ColF_colKInt
-- name    : Formalism.MainNotions.ColumnSystems.Pf.ColF.colKInt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T06:33:47.260937+00:00
-- url     : https://prove2.me/theorems/ac8c7b35-7167-5b87-ae2c-b9bc07b5a550
-- title:
--   Col F: col KInt
-- statement:
--   The Col F construction uses the col KInt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/HomGMonomial.lean#L98-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/HomGMonomial.lean#L98-L100

import Definitions.hex_ca.hex_ff.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColsS
import Definitions.hex_00.hex_fa.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColXRen
import Definitions.hex_5c.hex_2a.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColXSeg
import Definitions.hex_70.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_SgKSPowP
import Definitions.hex_6b.hex_ab.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_HomGMonomial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf Formalism.MainNotions.ColumnSystems.Pf.ColF
open Formalism.MainNotions.G MvPolynomial Formalism.MainNotions.LemmaBAlt Formalism.MainNotions.LemmaBAlt.B2 Formalism.MainNotions.ColumnSystems.Pf.Col Formalism.MainNotions.ColumnSystems.Pf.GenusGluing
variable {O : Type} [CommRing O] [IsDomain O] {N n : ℕ}

theorem Formalism.MainNotions.ColumnSystems.Pf.ColF.colKInt (ka : Fin (N + 1) → Fin n → ℤ) (c : ℤ) (J : Finset (Fin n)) :
    Kcol (KK O) ka c N J ∈ IntPol O (Fin N × Fin n) := by sorry
