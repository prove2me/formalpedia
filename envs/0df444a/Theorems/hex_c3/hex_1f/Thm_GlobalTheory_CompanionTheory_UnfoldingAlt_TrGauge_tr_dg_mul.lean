-- Prove2me | Theorems.hex_c3.hex_1f.Thm_GlobalTheory_CompanionTheory_UnfoldingAlt_TrGauge_tr_dg_mul
-- name    : GlobalTheory.CompanionTheory.UnfoldingAlt.TrGauge.tr_dg_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:56:35.413364+00:00
-- url     : https://prove2.me/theorems/c31f4e96-e329-5384-bc2e-5e83c2b56ee7
-- title:
--   Tr Gauge: tr dg mul
-- statement:
--   The Tr Gauge construction uses the tr dg mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerGL3AdelicDecay.lean#L47-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerGL3AdelicDecay.lean#L47-L56

import Mathlib
import Definitions.hex_1d.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TransposeInvProperties
import Definitions.hex_a2.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MaxCompactTransposeInvWeyl
import Definitions.hex_8f.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerTransformProperties
import Definitions.hex_77.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CstD
import Definitions.hex_d4.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerGL3AdelicDecay
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open Ad3.R (G2 Jd md Dt KA Set0 Coord LInv pt dia2 pri)
open GlobalTheory.CompanionTheory.UnfoldingAlt
open scoped NumberField.AdeleRing ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnfoldingAlt GlobalTheory.CompanionTheory.UnfoldingAlt.TrGauge

theorem GlobalTheory.CompanionTheory.UnfoldingAlt.TrGauge.tr_dg_mul (W : G3 → ℂ) (hW : ∀ (a : (𝔸[ℚ])ˣ) g, W (dg a a a * g) = W g) (a b : (𝔸[ℚ])ˣ) (k : G3) :
    tr W (dg (a * b) b 1 * k) = W (dg (b * a) a 1 * ((w3 : G3) * ti (dia dl3) * ti k)) := by sorry
