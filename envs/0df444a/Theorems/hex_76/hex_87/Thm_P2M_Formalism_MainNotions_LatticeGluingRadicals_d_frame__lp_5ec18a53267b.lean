-- Prove2me | Theorems.hex_76.hex_87.Thm_P2M_Formalism_MainNotions_LatticeGluingRadicals_d_frame__lp_5ec18a53267b
-- name    : P2M_Formalism_MainNotions_LatticeGluingRadicals_d_frame__lp_5ec18a53267b
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:05:59.462373+00:00
-- url     : https://prove2.me/theorems/7687454b-973e-5f65-917c-ac94dcb71859
-- title:
--   P2 M Formalism Main Notions Lattice Gluing Radicals d frame  lp 5ec18a53267b: P2 M Formalism Main Notions Lattice Gluing Radicals d frame  lp 5ec18a53267b
-- statement:
--   The P2 M Formalism Main Notions Lattice Gluing Radicals d frame  lp 5ec18a53267b construction uses the P2 M Formalism Main Notions Lattice Gluing Radicals d frame  lp 5ec18a53267b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LatticeGluingRadicals.lean#L4082-L4091
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LatticeGluingRadicals.lean#L4082-L4091

import Mathlib
import Definitions.hex_42.hex_45.Def_Formalism_GelfandTransference_HadamardGelfand_Hadamard
import Definitions.hex_82.hex_fc.Def_Formalism_FlagUnipotentLattices_SignaturePreservingEntryNorms
import Definitions.hex_4e.hex_c6.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualBasic
import Definitions.hex_ae.hex_d2.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualLattice
import Definitions.hex_e3.hex_58.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualOrthSum
import Definitions.hex_78.hex_6c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IndexBasic
import Definitions.hex_8b.hex_79.Def_Formalism_HermitianLattices_HermitianLatticesProofs_LocBasic
import Definitions.hex_d7.hex_ae.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobalAssemblyOfStatements
import Definitions.hex_cd.hex_88.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GluingLemmasAndTheorems
import Definitions.hex_6e.hex_dc.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SignatureConjugationInvariant
import Definitions.hex_95.hex_82.Def_Formalism_SharpRestriction_CuspSpanNormBounds_JExistsNatSmulMemL
import Definitions.hex_09.hex_db.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MExistsNatSmulMem
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LatticeGluingRadicals
open Formalism.BasicNotions Formalism.MainNotions.S.Lat NumberField Module IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable {T T' : E} {F : LFlag S r T} {F' : LFlag S r T'} {Λ : Submodule (𝓞 E) S.V}

theorem P2M_Formalism_MainNotions_LatticeGluingRadicals_d_frame__lp_5ec18a53267b {g : ℕ} (hFix : IsFixedConv Λ g F) (hzΛ : F.fl.z ∈ Λ)
    {ξ : Matrix (Fin (r + 1)) (Fin (r + 1)) (𝓞 E)} (hξ : AdmWit Λ g F F' ξ)
    (Q : HeightOneSpectrum (𝓞 E)) (hgQ : (g : 𝓞 E) ∈ Q.asIdeal) (b : Fin (r + 1)) :
    frame F' b ∈ d_lp Q Λ := by sorry

alias «Formalism».«MainNotions».«LatticeGluingRadicals».«d_frame'_lp» := P2M_Formalism_MainNotions_LatticeGluingRadicals_d_frame__lp_5ec18a53267b
