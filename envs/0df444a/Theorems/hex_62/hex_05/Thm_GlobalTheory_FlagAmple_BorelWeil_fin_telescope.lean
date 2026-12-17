-- Prove2me | Theorems.hex_62.hex_05.Thm_GlobalTheory_FlagAmple_BorelWeil_fin_telescope
-- name    : GlobalTheory.FlagAmple.BorelWeil.fin_telescope
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T00:38:42.524905+00:00
-- url     : https://prove2.me/theorems/62059bcd-4127-57f8-8254-66efc39ae072
-- title:
--   Borel Weil: fin telescope
-- statement:
--   The Borel Weil construction uses the fin telescope property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DivisorDecompositionFlagSteps.lean#L28-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DivisorDecompositionFlagSteps.lean#L28-L79

import Mathlib
import Definitions.hex_1c.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueLiesUnder
import Definitions.hex_f6.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetDivZero
import Definitions.hex_9d.hex_03.Def_Formalism_LocalToGlobal_LatticeGeometry_RealizationNorms_MkTauEmbInjective
import Definitions.hex_27.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DivisorDecompositionFlagSteps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
noncomputable section
open GlobalTheory GlobalTheory.FlagAmple GlobalTheory.FlagAmple.BorelWeil

theorem GlobalTheory.FlagAmple.BorelWeil.fin_telescope {M : Type*} [AddCommGroup M] (m : ℕ) (G : Fin m → M) (F : Fin m → ℤ) :
    ∑ a, F a • G a =
      ∑ i : {i : Fin m // 0 < (i : ℕ)}, (F i.1 - F ⟨i.1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.1.isLt⟩) •
          -(∑ a : Fin m, if (a : ℕ) < i.1 then G a else 0) +
        (if h : 0 < m then F ⟨m - 1, Nat.sub_lt h one_pos⟩ else 0) • ∑ a : Fin m, (if (a : ℕ) < m then G a else 0) := by sorry
