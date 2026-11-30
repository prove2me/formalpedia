-- Prove2me | Theorems.hex_d2.hex_4f.Thm_GlobalTheory_LatticeStabLocal_mem_stabGL_adele_iff
-- name    : GlobalTheory.LatticeStabLocal.mem_stabGL_adele_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:27:48.317035+00:00
-- url     : https://prove2.me/theorems/d24f168d-da8e-5e02-9031-1e7f2de14929
-- title:
--   Lattice Stab Local: mem stab GL adele iff
-- statement:
--   The Lattice Stab Local construction uses the mem stab GL adele iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MemStabGLAdeleIff.lean#L135-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MemStabGLAdeleIff.lean#L135-L168

import Mathlib
import Definitions.hex_62.hex_ff.Def_Formalism_LocalRingCardinality_DataLevel
import Definitions.hex_5b.hex_8a.Def_Formalism_LocalRingCardinality_DataLevelD
import Definitions.hex_8f.hex_6e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GapAtLeast
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_04.hex_38.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Levelaf
import Definitions.hex_4e.hex_df.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemStabGLAdeleIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.MainNotions.StandardLattice
open scoped TensorProduct
open GlobalTheory GlobalTheory.LatticeStabLocal
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : Type}
  (N : Submodule (𝓞 E) (n → E))
local notation "𝔸" => FiniteAdeleRing (𝓞 F) F

theorem GlobalTheory.LatticeStabLocal.mem_stabGL_adele_iff [Fintype n] [DecidableEq n] [Module.Finite (𝓞 E) N]
    (g : GL n (E ⊗[F] 𝔸)) :
    g ∈ stabGL (latS 𝔸 (tensInt (F := F) 𝔸 (intOE E) (intAd F)) N) ↔
      ∀ v : HeightOneSpectrum (𝓞 F), bc (prV (E := E) v) g ∈
        stabGL (latS (v.adicCompletion F) (tensInt (F := F) (v.adicCompletion F) (intOE E)
          (v.adicCompletionIntegers F).toSubring) N) := by sorry
