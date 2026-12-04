-- Prove2me | Theorems.hex_c6.hex_07.Thm_Formalism_L2_SG_Pf_LocModel_clK_core
-- name    : Formalism.L2.SG.Pf.LocModel.clK_core
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T19:56:42.709212+00:00
-- url     : https://prove2.me/theorems/c6074c4a-b94b-54ae-a08a-cb86d74aaaa4
-- title:
--   Loc Model: cl K core
-- statement:
--   The Loc Model construction uses the cl K core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LocModel.lean#L1589-L1733
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LocModel.lean#L1589-L1733

import Mathlib
import Definitions.hex_b1.hex_2e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DataCut
import Definitions.hex_53.hex_b3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SupportProposition
import Definitions.hex_e5.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_DataInst
import Definitions.hex_f8.hex_27.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_LocalModelsSplitCofinite
import Definitions.hex_d2.hex_e1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ProductFormulaHaar_BasisEApply
import Definitions.hex_6f.hex_e8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ProductFormulaHaar_DenEqOneOfForallPadicNormLeOne
import Definitions.hex_d0.hex_4a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalOrbitGerms
import Definitions.hex_5f.hex_47.Def_Formalism_DoubleCosetMeasures_LatticeCoset
import Definitions.hex_69.hex_43.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocModel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LocModel
open NumberField IsDedekindDomain ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.FourierDecayAlt Formalism.L2.SG.DataInst
open Classical
variable {D : Formalism.BasicNotions.D7}

theorem Formalism.L2.SG.Pf.LocModel.clK_core {δ : ∀ p : PlF D, (D.s.atP p).Fp}
    {M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep} (hA : ∀ p, Agree δ M p) (T T' i : ℕ)
    (Y : Finset (TB.Pt D.host.E)) :
    ∃ (P : Type) (_ : Fintype P) (pl : P → PB.Place D.host.E) (η : ∀ p, TB.Pt D.host.E → A5.Point (pl p).K)
      (cl : P → TB.Pt D.host.E → Option D.host.E) (d : P → TB.Pt D.host.E → ℂ) (a : TB.Pt D.host.E → ℝ),
      ∀ x ∈ Y, ∀ y ∈ Y, KrOf δ M T T' i x y = (a x : ℂ) * a y *
        ∏ p, if cl p x = cl p y then
          d p x * (starRingEnd ℂ) (d p y) * A5.Kp (pl p).R (pl p).ψ (η p x) (η p y) else 0 := by sorry
