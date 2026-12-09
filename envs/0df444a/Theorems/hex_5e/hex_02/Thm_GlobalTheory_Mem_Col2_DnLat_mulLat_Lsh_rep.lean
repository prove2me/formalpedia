-- Prove2me | Theorems.hex_5e.hex_02.Thm_GlobalTheory_Mem_Col2_DnLat_mulLat_Lsh_rep
-- name    : GlobalTheory.Mem.Col2.DnLat.mulLat_Lsh_rep
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-09T00:33:48.051284+00:00
-- url     : https://prove2.me/theorems/5e02f0b4-63d1-5039-aa1e-4200e017dbf7
-- title:
--   Dn Lat: mul Lat Lsh rep
-- statement:
--   The Dn Lat construction uses the mul Lat Lsh rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DownMoveLocalDualLatticeEqLevelPrime.lean#L64-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DownMoveLocalDualLatticeEqLevelPrime.lean#L64-L81

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Definitions.hex_3b.hex_b5.Def_Formalism_LocalToGlobal_Columns_TiedLv
import Definitions.hex_a3.hex_ce.Def_Formalism_LocalToGlobal_Columns_TiedUpDnA
import Definitions.hex_d1.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DownMoveLocalDualLatticeEqLevelPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.DnLat
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
variable {ST SG : Finset (HeightOneSpectrum (𝓞 E))}

theorem GlobalTheory.Mem.Col2.DnLat.mulLat_Lsh_rep {K : Type} [Field K] [NumberField K] [StarRing K] (S : GStep E K n) (hS : S.Ok) (b : S.β) (d : S.D b)
    {γ : Matrix (Fin n) (Fin n) E} (hγ : γ = (S.gam b (S.mv b d) : Matrix (Fin n) (Fin n) E)) :
    Formalism.L2.Forms.mulLat γ (S.Lsh b (S.rep (S.cl b d))) = S.Lsh b d := by sorry
