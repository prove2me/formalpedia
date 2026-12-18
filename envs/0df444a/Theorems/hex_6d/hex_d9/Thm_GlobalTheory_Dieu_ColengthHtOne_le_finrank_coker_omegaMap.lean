-- Prove2me | Theorems.hex_6d.hex_d9.Thm_GlobalTheory_Dieu_ColengthHtOne_le_finrank_coker_omegaMap
-- name    : GlobalTheory.Dieu.ColengthHtOne.le_finrank_coker_omegaMap
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T04:30:07.262723+00:00
-- url     : https://prove2.me/theorems/6dd9a9a1-182b-5664-b6fa-10a4dd380ddc
-- title:
--   Colength Ht One: le finrank coker omega Map
-- statement:
--   The Colength Ht One construction uses the le finrank coker omega Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KernelDegreeLeDieudonneColengthOfHeightOne.lean#L24-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KernelDegreeLeDieudonneColengthOfHeightOne.lean#L24-L51

import Mathlib
import Definitions.hex_37.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RedSurjective
import Definitions.hex_89.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerEqRangeOfRangeEqKer
import Definitions.hex_d9.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobKerIdealLeAugIdeal
import Definitions.hex_b0.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ColengthRangeMapGeStatement
import Definitions.hex_be.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CotangentKernelEqCokerOmegaMapStatement
import Definitions.hex_32.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsQuotientKernelSupFrobeniusKernelStatement
import Definitions.hex_62.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankQuotKernelIdealEqBeyondExponent
import Definitions.hex_6c.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsogenousPDivGroupFinrankOmegaDualStatement
import Definitions.hex_69.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankFrobeniusKernelHopfLePowCotangent
import Definitions.hex_c6.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankRigidExtensionsEqHeightAndDimAddDual
import Definitions.hex_e8.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KernelDegreeLeDieudonneColengthOfHeightOne
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct Coalgebra Bialgebra GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Dieu
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Dieu GlobalTheory.Dieu.ColengthHtOne
open Module
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k]

theorem GlobalTheory.Dieu.ColengthHtOne.le_finrank_coker_omegaMap [CharP k p] (G H : PDivGroup p k) (q : G ⟶ H) (q' : H ⟶ G) (e : ℕ)
    (h1 : q ≫ q' = (p : ℤ_[p]) • 𝟙 G) (hF : frobKerIdeal p k (G.A 1) ≤ kerIdeal (q.app 1))
    (he : HasLogDeg q e) : e ≤ finrank k (G.omega ⧸ LinearMap.range (omegaMap G H q)) := by sorry
