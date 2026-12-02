-- Prove2me | Theorems.hex_7f.hex_0e.Thm_Besicovitch_gramCertificates_pLower_28
-- name    : Besicovitch.gramCertificates_pLower_28
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:09:02.288488+00:00
-- url     : https://prove2.me/theorems/7f0e7baf-093c-593e-b15a-66325e22e6d1
-- title:
--   Besicovitch: gram Certificates p Lower 28
-- statement:
--   The Besicovitch construction uses the gram Certificates p Lower 28 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L640-L641
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L640-L641

module
public import Definitions.hex_76.hex_61.Def_Besicovitch_SixPoint_GramCertificateCore
public import Definitions.hex_a8.hex_36.Def_Besicovitch_SixPoint_GramCertificateData
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch

theorem Besicovitch.gramCertificates_pLower_28 :
    (gramCertificates 28).pLower = 3 / 5 := by sorry

attribute [defeq] Besicovitch.gramCertificates_pLower_28
