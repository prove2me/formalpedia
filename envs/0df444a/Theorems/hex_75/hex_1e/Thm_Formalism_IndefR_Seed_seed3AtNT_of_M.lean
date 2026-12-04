-- Prove2me | Theorems.hex_75.hex_1e.Thm_Formalism_IndefR_Seed_seed3AtNT_of_M
-- name    : Formalism.IndefR.Seed.seed3AtNT_of_M
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T22:35:59.65369+00:00
-- url     : https://prove2.me/theorems/751ef829-9132-5786-bfc0-20cb638e4623
-- title:
--   Seed: seed3 At NT of M
-- statement:
--   The Seed construction uses the seed3 At NT of M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FrameExistence/InitialDataUntwistedOfModelChoice.lean#L199-L205
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FrameExistence/InitialDataUntwistedOfModelChoice.lean#L199-L205

import Definitions.hex_df.hex_26.Def_Formalism_LocalToGlobal_IndefiniteReal_WeakCharacterisationWithError
import Definitions.hex_a7.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_BaseSt
import Definitions.hex_06.hex_55.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_InitialDataUntwistedOfModelChoice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open scoped TensorProduct InnerProductSpace
open Formalism Formalism.IndefR Formalism.IndefR.Seed
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 I0 T : Type}
variable {A3 : FamIn3 D.what₂.LL G Pl0 I0 (List ℕ) T D.R.m} {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]

theorem Formalism.IndefR.Seed.seed3AtNT_of_M {F : Face3 D A3} {ψ : AddChar (AF D.host.F) ℂ} {L : LevCh D T} {MW : ∀ i σ, DSModel (Wc D i) (parAt (Wc D i) σ)}
    {eG : G ≃* G0 L.Pg D.R.r} {MX : DSModel D.sp.X' (parB (Ptw D) D.R.m)}
    {Pr : ∀ (M : DSModel D.sp.X' (parB (Ptw D) D.R.m)) (c : CoefA D.sp.X') (cv : ∀ i, CoefA (Vc D i)),
      (c.W →ₗ[ℂ] SmT M →ₗ[ℂ] ℂ) → Prop}
    (h : Seed3AtNTM D A3 Ks F ψ L MW eG MX Pr) : Seed3AtNT D A3 Ks F ψ L := by sorry
