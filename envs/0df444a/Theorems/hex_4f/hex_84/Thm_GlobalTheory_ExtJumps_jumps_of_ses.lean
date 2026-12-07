-- Prove2me | Theorems.hex_4f.hex_84.Thm_GlobalTheory_ExtJumps_jumps_of_ses
-- name    : GlobalTheory.ExtJumps.jumps_of_ses
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T11:21:47.828211+00:00
-- url     : https://prove2.me/theorems/4f84b9fb-e637-54d9-aa45-e58210a35d02
-- title:
--   Ext Jumps: jumps of ses
-- statement:
--   The Ext Jumps construction uses the jumps of ses property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CrystallineExtensionOfJumps.lean#L19-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CrystallineExtensionOfJumps.lean#L19-L60

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_10.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotentialPhiSub
import Definitions.hex_d3.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteClassesSubsetAdmissibleOfGoodO
import Definitions.hex_9f.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCrystallineIffMemH1f
import Definitions.hex_26.hex_93.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAdaptedOfSurjective
import Definitions.hex_6f.hex_df.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineExtensionOfJumps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
open GlobalTheory GlobalTheory.ExtJumps
open Module Formalism.MainNotions.N GlobalTheory.IndefiniteRowSideFullHecke.DualExactSequence
set_option maxHeartbeats 1000000

theorem GlobalTheory.ExtJumps.jumps_of_ses {l : ℕ} [Fact l.Prime] {P : LocPrime l} {AI : LocAinf l P} (Tt : LocTied l P AI)
    {K LL : FinExt l} (T T₁ T₂ : Lat K LL) (f : T.V →ₗ[↥LL.1] T₁.V) (g : T₁.V →ₗ[↥LL.1] T₂.V)
    (hses : IsSES f g) (hdr0 : IsDR (P.PD K) T.ρ) (hdr1 : IsDR (P.PD K) T₁.ρ) (hdr2 : IsDR (P.PD K) T₂.ρ)
    (τ : Emb K LL) (h2 : ∀ b : ℤ, finrank ↥LL.1 ↥(FildR (P.PD K) T₂.ρ τ b) = if b ≤ 0 then 1 else 0)
    (U : Set ℤ) (hU : (0 : ℤ) ∈ U) (hJ : JumpsInV (P.PD K) T.ρ τ U) : JumpsInV (P.PD K) T₁.ρ τ U := by sorry
