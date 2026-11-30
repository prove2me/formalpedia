-- Prove2me | Theorems.hex_6c.hex_65.Thm_GlobalTheory_CompanionTheory_SatakeBessel_key
-- name    : GlobalTheory.CompanionTheory.SatakeBessel.key
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T15:52:01.217176+00:00
-- url     : https://prove2.me/theorems/6c653b13-ed58-57c8-9ede-92faf6aa6f5c
-- title:
--   Satake Bessel: key
-- statement:
--   The Satake Bessel construction uses the key property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsUnitOfOneAdd.lean#L318-L372
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsUnitOfOneAdd.lean#L318-L372

import Mathlib
import Definitions.hex_18.hex_02.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_FormQuasiInvariantMirabolic
import Definitions.hex_d9.hex_de.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUnitOfOneAdd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.Automorphic GroundTheory.Automorphic.GLnLocal GroundTheory.Automorphic.Iwasawa
  GroundTheory.Automorphic.Spherical PositivityTheory.JacquetShalikaLocal
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SatakeBessel
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F] {μ : Measure F} [μ.IsAddHaarMeasure] {ψ : AddChar F ℂ} {n : ℕ}
  {V : Type} [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.CompanionTheory.SatakeBessel.key (hL0 : L0) (hL2 : L2) (hL3c : ColumnsMirabolic) (hψ : PsiOK ψ) (hn : 1 < n) (i₀ : Fin n)
    (h₀ : (i₀ : ℕ) = 0) {ρ : Representation ℂ (GL (Fin n) F) V} (hs : Smooth ρ)
    {l : V →ₗ[ℂ] ℂ} {B B' : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ} (hB : Inv ρ ψ l 1 B) (hC : Char μ ρ ψ 0 B B')
    (v : V) (hv : ∀ g ∈ integralGL F n, ρ g v = v) (j : ℕ) :
    B' (ρ (dg i₀ (uniformizerUnit F ^ j)) v) (ρ (dg i₀ (uniformizerUnit F ^ j)) v) =
      ((Measures.modulus ((uniformizerUnit F ^ j : Fˣ) : F) : ℝ) : ℂ) *
        (((Measures.modulus ((uniformizerUnit F ^ j : Fˣ) : F) : ℝ) : ℂ) ^ (n - 1 - 1) *
          ∫ x in lat F (0 + 1) (j + 1),
            ψ (-((fun _ => ((uniformizerUnit F ^ j : Fˣ) : F)) ⬝ᵥ x)) * B v (ρ (col n 0 x) v)
              ∂(Measure.pi fun _ => μ)) := by sorry
