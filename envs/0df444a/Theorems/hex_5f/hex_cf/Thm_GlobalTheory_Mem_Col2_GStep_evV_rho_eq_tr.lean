-- Prove2me | Theorems.hex_5f.hex_cf.Thm_GlobalTheory_Mem_Col2_GStep_evV_rho_eq_tr
-- name    : GlobalTheory.Mem.Col2.GStep.evV_rho_eq_tr
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T10:55:59.949765+00:00
-- url     : https://prove2.me/theorems/5fcf8e89-9af7-50e3-b689-0cec6dc9bda7
-- title:
--   GStep: ev V rho eq tr
-- statement:
--   The GStep construction uses the ev V rho eq tr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HermitianLatticeChartFamilyLawBasis.lean#L71-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HermitianLatticeChartFamilyLawBasis.lean#L71-L82

import Mathlib
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_ed.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianLatticeChartFamilyLawBasis
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms
open GlobalTheory.Mem.Col2.GStep
variable {E K ι : Type} [Field E] [NumberField E] [StarRing E] [Field K] [NumberField K] [StarRing K] [Fintype ι] {n : ℕ}
  (S : GStep E K n) (emb : ι → E →+* K) (σ : K →+* ℂ) (lam : ι → DomWeight n)
omit [StarRing E] [StarRing K]

theorem GlobalTheory.Mem.Col2.GStep.evV_rho_eq_tr (b : S.β) (g : S.G b) (F : VV K lam) :
    evV emb (1 : Matrix (Fin n) (Fin n) E) lam σ (S.rho emb lam b g F) =
      S.tr emb σ b g (evV emb (1 : Matrix (Fin n) (Fin n) E) lam σ F) := by sorry
