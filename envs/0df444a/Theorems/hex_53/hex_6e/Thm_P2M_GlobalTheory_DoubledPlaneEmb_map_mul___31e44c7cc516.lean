-- Prove2me | Theorems.hex_53.hex_6e.Thm_P2M_GlobalTheory_DoubledPlaneEmb_map_mul___31e44c7cc516
-- name    : P2M_GlobalTheory_DoubledPlaneEmb_map_mul___31e44c7cc516
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:26:20.085118+00:00
-- url     : https://prove2.me/theorems/536ed073-b74e-5df7-b2a2-5057776bdb81
-- title:
--   P2 M Global Theory Doubled Plane Emb map mul   31e44c7cc516: P2 M Global Theory Doubled Plane Emb map mul   31e44c7cc516
-- statement:
--   The P2 M Global Theory Doubled Plane Emb map mul   31e44c7cc516 construction uses the P2 M Global Theory Doubled Plane Emb map mul   31e44c7cc516 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatBoundTuple.lean#L235-L236
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatBoundTuple.lean#L235-L236

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_5b.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsDblOf
import Definitions.hex_6a.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatBoundTuple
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
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.MixXChar
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.DoubledPlaneEmb
open Matrix
variable {F E : Type} [Field F] [Field E] [Algebra F E] [CharZero E] {σ : E →ₐ[F] E} {n n₁ : ℕ}
  {J : Matrix (Fin n) (Fin n) E} {J₁ : Matrix (Fin n₁) (Fin n₁) E} {ι : Matrix (Fin n) (Fin n₁) E} {x y : Fin n → E}

theorem P2M_GlobalTheory_DoubledPlaneEmb_map_mul___31e44c7cc516 {a b c : Type} [Fintype b] (M : Matrix a b E) (N : Matrix b c E) :
    (M * N).map σ = M.map σ * N.map σ := by sorry

alias «GlobalTheory».«DoubledPlaneEmb».«map_mul_σ» := P2M_GlobalTheory_DoubledPlaneEmb_map_mul___31e44c7cc516
