-- Prove2me | Theorems.hex_6d.hex_44.Thm_GlobalTheory_ColPeriod_dualFr_tauLat_tilN
-- name    : GlobalTheory.ColPeriod.dualFr_tauLat_tilN
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T20:19:56.030169+00:00
-- url     : https://prove2.me/theorems/6d4443dd-4d77-58ea-a838-4fb897d1f597
-- title:
--   Col Period: dual Fr tau Lat til N
-- statement:
--   The Col Period construction uses the dual Fr tau Lat til N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NotDvdCardOfInjective.lean#L124-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NotDvdCardOfInjective.lean#L124-L154

import Mathlib
import Definitions.hex_7e.hex_71.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_BadPrimesPeriodBound
import Definitions.hex_ad.hex_cb.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_InterlacingEquivariance
import Definitions.hex_b1.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsMulAddEqOneOfNotMem
import Definitions.hex_88.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TransportedWeylLatticeHermitianDuality
import Definitions.hex_38.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ActPMemLocPDelStdOfIsBasisAt
import Definitions.hex_20.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NotDvdCardOfInjective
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
open GlobalTheory GlobalTheory.ColPeriod
open NumberField IsDedekindDomain Formalism.L2.Col Formalism.HermitianLatticesTheory Formalism.BasicNotions Formalism.L2.DIV Polynomial
open scoped Matrix
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] {n : ℕ}
omit [Fintype ι]

theorem GlobalTheory.ColPeriod.dualFr_tauLat_tilN {E : Type} [Field E] [NumberField E] [StarRing E] (emb : ι → E →+* K) (τ : ι)
    (L : Submodule (𝓞 E) (Sp E n)) :
    dualFr (tauLat emb τ (tilN L)) = Br.sumLat rfl (dualFr (tauLat emb τ L)) 1 := by sorry
