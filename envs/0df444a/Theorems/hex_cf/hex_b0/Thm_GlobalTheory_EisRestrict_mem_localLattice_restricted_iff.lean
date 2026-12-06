-- Prove2me | Theorems.hex_cf.hex_b0.Thm_GlobalTheory_EisRestrict_mem_localLattice_restricted_iff
-- name    : GlobalTheory.EisRestrict.mem_localLattice_restricted_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:56:34.975137+00:00
-- url     : https://prove2.me/theorems/cfb05e1e-b4d1-53ef-9480-71a8c9516028
-- title:
--   Eis Restrict: mem local Lattice restricted iff
-- statement:
--   The Eis Restrict construction uses the mem local Lattice restricted iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RestrictedLocalLatticeMembership.lean#L122-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RestrictedLocalLatticeMembership.lean#L122-L137

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_c9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransv
import Definitions.hex_5c.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLineReps
import Definitions.hex_fd.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLatticeZeroTorus
import Definitions.hex_fe.hex_8f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsConstAlongSingleton_e9345436ce1f836b
import Definitions.hex_98.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictedLocalLatticeMembership
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes GlobalTheory.EisRestrict
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.EisRestrict
open LatLocPre

theorem GlobalTheory.EisRestrict.mem_localLattice_restricted_iff : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (n : ℕ)
    (J : Matrix (Fin n) (Fin n) E) (r : ℕ) (X Y : Matrix (Fin n) (Fin (r + 1)) E),
    IsCMExt F E σ → IsHermND σ J → IsWittFrame σ J X Y →
    ∀ (L : Submodule (𝓞 E) (Fin n → E)) (a : GL (Fin n) (AF F ⊗[F] E)), GlobalTheory.EisLine.IsAdapted σ J X Y L a →
    ∀ (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) (u : Fin (dim σ J X Y) → Fv F v ⊗[F] E),
      u ∈ latLoc F (L0 σ J X Y L) v ↔ (P σ J X Y).map (inclR (F := F) (Fv F v)) *ᵥ u ∈ latLoc F L v := by sorry
