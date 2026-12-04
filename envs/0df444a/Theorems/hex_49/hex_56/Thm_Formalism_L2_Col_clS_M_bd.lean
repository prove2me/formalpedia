-- Prove2me | Theorems.hex_49.hex_56.Thm_Formalism_L2_Col_clS_M_bd
-- name    : Formalism.L2.Col.clS_M_bd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:27:34.804496+00:00
-- url     : https://prove2.me/theorems/4956b270-7ac4-518b-9612-655862acb19e
-- title:
--   Col: cl S M bd
-- statement:
--   The Col construction uses the cl S M bd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/FreePointColumnFormula.lean#L298-L313
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/FreePointColumnFormula.lean#L298-L313

import Definitions.hex_ef.hex_01.Def_Formalism_LocalToGlobal_Columns_ReductionExistsInLatticeStabilizerHolds
import Definitions.hex_1f.hex_bc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnfoldingEquivalence_CompSymmComp
import Definitions.hex_15.hex_c8.Def_Formalism_LocalToGlobal_Columns_FreePointColumnFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
open Classical
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ} {n' n c : ℕ}

theorem Formalism.L2.Col.clS_M_bd {a e : ℕ} {y : HomE E n' n} (hy : ∀ s l, IntAt P ((q : E) ^ a * y (Pi.single s 1) l)) {t : Loc.FC n' (c + 1) n c → E}
    {σ : ℕ} (ht : ∀ p : Loc.FC n' (c + 1) n c, p.1.2.1 - n' < σ → IntAt P ((q : E) ^ (a + (p.1.2.1 - n' + 1) * e) * t p))
    (s' : Fin (n' + (c + 1))) (hs' : s'.1 < n' + σ) (l : Fin (n + c)) :
    IntAt P ((q : E) ^ (a + σ * e) * Loc.xx1 y t (Pi.single s' 1) l) := by sorry
