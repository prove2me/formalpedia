-- Prove2me | Theorems.hex_88.hex_96.Thm_GlobalTheory_MixedLocalChains_exists_period_localFin_imp_local
-- name    : GlobalTheory.MixedLocalChains.exists_period_localFin_imp_local
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T18:39:57.41449+00:00
-- url     : https://prove2.me/theorems/88962efb-cd25-559b-ab92-47b747280ef3
-- title:
--   Mixed Local Chains: exists period local Fin imp local
-- statement:
--   The Mixed Local Chains construction uses the exists period local Fin imp local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPeriodLocalFinImpLocal.lean#L58-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPeriodLocalFinImpLocal.lean#L58-L97

import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_6d.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPeriodLocalFinImpLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.DegreeFormula Formalism.MainNotions.LatticeTransfer Formalism.MainNotions.WeightThresholdDefs
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains
set_option autoImplicit false
noncomputable section
open GlobalTheory.MixedLocalChains.Period

theorem GlobalTheory.MixedLocalChains.exists_period_localFin_imp_local : ∀ (D : D7) (p : ℕ) [Fact p.Prime], ∃ o : ℕ, 0 < o ∧ (∀ τ : Emb D p, (phiPow D (p := p) 1)^[o] τ = τ) ∧ ∀ (N : ℕ) (rk : Emb D p → ℕ) (M : DV.Mdl D p N rk), LocalFin M o → Local M := by sorry
