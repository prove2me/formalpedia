-- Prove2me | Theorems.hex_b1.hex_4f.Thm_Besicovitch_gramCertificates_pLower_16
-- name    : Besicovitch.gramCertificates_pLower_16
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:07:13.471496+00:00
-- url     : https://prove2.me/theorems/b14fedff-315b-56b6-a53b-6ef52c857770
-- title:
--   Besicovitch: gram Certificates p Lower 16
-- statement:
--   The Besicovitch construction uses the gram Certificates p Lower 16 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L496-L497
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L496-L497

module
public import Definitions.hex_76.hex_61.Def_Besicovitch_SixPoint_GramCertificateCore
public import Definitions.hex_a8.hex_36.Def_Besicovitch_SixPoint_GramCertificateData
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch

theorem Besicovitch.gramCertificates_pLower_16 :
    (gramCertificates 16).pLower = 3 / 5 := by sorry

attribute [defeq] Besicovitch.gramCertificates_pLower_16
